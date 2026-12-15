//! Final form of the generated Lean modules.
//!
//! The emitters write each module as plain text: a few `import` lines, then a body that opens its
//! own namespace. [`ModuleBuf::finish`] turns that text into the file that Lean's module system
//! checks: a license header, `module`, `public import` lines, a module docstring,
//! `@[expose] public section`, and the body wrapped in the namespace [`NAMESPACE`].

use std::io::{self, Write};
use std::path::Path;
use std::sync::OnceLock;

/// Namespace that contains every generated and hand-written declaration of the certificate.
pub const NAMESPACE: &str = "BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice";

/// The machine, in the RLE notation used by `bbchallenge` and cryptids.
pub const MACHINE_RLE: &str = "1RB---3RA2LA2RB_2LB3LA4LB4RA0RA";

/// Root of the Lean module names of this repository (`BB25Holdout07.<Name>`).
pub const DEFAULT_PREFIX: &str = "BB25Holdout07";

/// License header and `module` keyword that start every Lean file.
pub const HEADER: &str = "/-\nCopyright (c) 2026 tonerio. All rights reserved.\n\
Released under Apache 2.0 license as described in the file LICENSE.\n-/\nmodule\n";

static PREFIX: OnceLock<String> = OnceLock::new();

/// Set the module-name prefix used in `public import` lines. Only the first call has an effect.
pub fn set_prefix(prefix: &str) {
    let _ = PREFIX.set(prefix.to_string());
}

/// The module-name prefix in effect.
pub fn prefix() -> &'static str {
    PREFIX.get().map(String::as_str).unwrap_or(DEFAULT_PREFIX)
}

/// Check that `prefix` is a dotted Lean module name made of plain identifiers.
pub fn valid_prefix(prefix: &str) -> bool {
    !prefix.is_empty()
        && prefix.split('.').all(|part| {
            let mut chars = part.chars();
            matches!(chars.next(), Some(c) if c.is_ascii_alphabetic() || c == '_')
                && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
}

/// Split the leading `import X` lines off `raw`. Blank lines between them are skipped.
/// Returns the imported module names and the rest of the text.
pub fn split_imports(raw: &str) -> Result<(Vec<String>, &str), String> {
    let mut imports = Vec::new();
    let mut pos = 0usize;
    for line in raw.split_inclusive('\n') {
        let t = line.trim();
        if let Some(name) = t.strip_prefix("import ") {
            let name = name.trim();
            if name.is_empty() || name.contains(char::is_whitespace) {
                return Err(format!("malformed import line: {t:?}"));
            }
            imports.push(name.to_string());
        } else if !t.is_empty() {
            break;
        }
        pos += line.len();
    }
    let rest = &raw[pos..];
    if rest.lines().any(|l| l.trim_start().starts_with("import ")) {
        return Err("import line after the header block".to_string());
    }
    Ok((imports, rest))
}

/// Turn the raw text written by an emitter into the final text of a Lean module.
///
/// `doc` is the body of the module docstring (without the `/-!` and `-/` delimiters).
pub fn wrap(prefix: &str, doc: &str, raw: &str) -> Result<String, String> {
    let (imports, rest) = split_imports(raw)?;
    let mut out = String::with_capacity(raw.len() + doc.len() + 512);
    out.push_str(HEADER);
    out.push('\n');
    for name in &imports {
        out.push_str(&format!("public import {prefix}.{name}\n"));
    }
    if !imports.is_empty() {
        out.push('\n');
    }
    out.push_str("/-!\n");
    out.push_str(doc.trim_matches('\n'));
    out.push_str("\n-/\n\n@[expose] public section\n\n");
    out.push_str(&format!("namespace {NAMESPACE}\n\n"));
    out.push_str(rest.trim_matches('\n'));
    out.push_str(&format!("\n\nend {NAMESPACE}\n"));
    Ok(out)
}

/// Docstring of a generated module: a title line, the description, and a pointer to the generator.
pub fn docstring(name: &str, description: &str) -> String {
    format!(
        "# `{MACHINE_RLE}` (`BB(2,5)` `#07`) — `{name}`\n\n{}\n\n\
         Written by `generator/`; regenerate rather than edit.",
        description.trim()
    )
}

/// Describe interval indices in prose: `interval 28`, `intervals 24 through 25` (consecutive) or
/// `intervals 54, 62, 70`.
pub fn intervals(ks: &[usize]) -> String {
    match ks {
        [] => "no intervals".to_string(),
        [k] => format!("interval {k}"),
        _ if ks.windows(2).all(|w| w[1] == w[0] + 1) => {
            format!("intervals {} through {}", ks[0], ks[ks.len() - 1])
        }
        _ => format!("intervals {}", ks.iter().map(|k| k.to_string()).collect::<Vec<_>>().join(", ")),
    }
}

/// In-memory buffer for one module; written to disk by [`ModuleBuf::finish`].
pub struct ModuleBuf {
    buf: Vec<u8>,
}

impl ModuleBuf {
    pub fn new() -> Self {
        Self { buf: Vec::new() }
    }

    /// Wrap the buffered text as module `name` and write `out_dir/<name>.lean`.
    pub fn finish(self, out_dir: &Path, name: &str, description: &str) -> io::Result<()> {
        let bad = |e: String| io::Error::new(io::ErrorKind::InvalidData, format!("{name}: {e}"));
        let raw = String::from_utf8(self.buf).map_err(|e| bad(e.to_string()))?;
        let text = wrap(prefix(), &docstring(name, description), &raw).map_err(bad)?;
        std::fs::write(out_dir.join(format!("{name}.lean")), text)
    }
}

impl Write for ModuleBuf {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        self.buf.extend_from_slice(data);
        Ok(data.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wrap_with_imports() {
        let raw = "import A\nimport B\nnamespace X\nbody\nend X\n";
        let got = wrap("P", "# T\n\nText.", raw).unwrap();
        let want = format!(
            "{HEADER}\npublic import P.A\npublic import P.B\n\n/-!\n# T\n\nText.\n-/\n\n\
             @[expose] public section\n\nnamespace {NAMESPACE}\n\nnamespace X\nbody\nend X\n\n\
             end {NAMESPACE}\n"
        );
        assert_eq!(got, want);
    }

    #[test]
    fn wrap_without_imports() {
        let got = wrap("P", "Doc.", "namespace X\nend X\n").unwrap();
        assert!(got.starts_with(&format!("{HEADER}\n/-!\nDoc.\n-/\n")));
        assert!(!got.contains("public import"));
        assert!(got.ends_with(&format!("namespace X\nend X\n\nend {NAMESPACE}\n")));
    }

    #[test]
    fn wrap_keeps_the_body_verbatim() {
        let body = "namespace X\n\n  theorem t : True := trivial   \n\n\nend X";
        let got = wrap("P", "Doc.", &format!("import A\n\n\n{body}\n\n")).unwrap();
        assert!(got.contains(&format!("namespace {NAMESPACE}\n\n{body}\n\nend {NAMESPACE}\n")));
    }

    #[test]
    fn wrap_rejects_a_late_import() {
        assert!(wrap("P", "Doc.", "import A\nnamespace X\nimport B\nend X\n").is_err());
        assert!(wrap("P", "Doc.", "import A B\nnamespace X\nend X\n").is_err());
    }

    #[test]
    fn header_names_the_author_only() {
        assert!(HEADER.contains("Copyright (c) 2026 tonerio."));
        assert!(!HEADER.contains("Google"));
        assert!(HEADER.ends_with("-/\nmodule\n"));
    }

    #[test]
    fn prefix_validation() {
        assert!(valid_prefix("BB25Holdout07"));
        assert!(valid_prefix("BusyBeaver.BB25.Halt.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA"));
        assert!(!valid_prefix(""));
        assert!(!valid_prefix("A..B"));
        assert!(!valid_prefix("1A"));
        assert!(!valid_prefix("A B"));
        assert_eq!(prefix(), DEFAULT_PREFIX);
    }

    #[test]
    fn interval_lists() {
        assert_eq!(intervals(&[]), "no intervals");
        assert_eq!(intervals(&[28]), "interval 28");
        assert_eq!(intervals(&[24, 25]), "intervals 24 through 25");
        assert_eq!(intervals(&[0, 1, 2]), "intervals 0 through 2");
        assert_eq!(intervals(&[54, 62, 70]), "intervals 54, 62, 70");
    }

    #[test]
    fn docstring_has_title_and_generator_note() {
        let d = docstring("Tier0_Scalar3", " Text. ");
        assert!(d.starts_with("# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `Tier0_Scalar3`\n\nText.\n"));
        assert!(d.ends_with("Written by `generator/`; regenerate rather than edit."));
    }
}
