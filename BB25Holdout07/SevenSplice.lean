/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BB25Holdout07.SevenWalls95
public import BB25Holdout07.SevenTerminalHalt

/-!
# `1RB---3RA2LA2RB_2LB3LA4LB4RA0RA` (`BB(2,5)` `#07`) — `SevenSplice`

Splicing. `regularIntervals` says that `Lifts eventK_post event(K+1)_pre` holds for K = 0 to 94, the
95 intervals between consecutive events. `splice_reaches` joins these with the walls of
`SevenWalls95` into `Lifts event0_pre event95_pre`, and `splice_halts` combines that with
`SevenBoot401` and `SevenTerminalHalt` into `Halts sevenTM blankCfg`.
-/

@[expose] public section

namespace BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice

namespace Seven
def regularIntervals : Prop :=
  Lifts event0_post event1_pre ∧
  Lifts event1_post event2_pre ∧
  Lifts event2_post event3_pre ∧
  Lifts event3_post event4_pre ∧
  Lifts event4_post event5_pre ∧
  Lifts event5_post event6_pre ∧
  Lifts event6_post event7_pre ∧
  Lifts event7_post event8_pre ∧
  Lifts event8_post event9_pre ∧
  Lifts event9_post event10_pre ∧
  Lifts event10_post event11_pre ∧
  Lifts event11_post event12_pre ∧
  Lifts event12_post event13_pre ∧
  Lifts event13_post event14_pre ∧
  Lifts event14_post event15_pre ∧
  Lifts event15_post event16_pre ∧
  Lifts event16_post event17_pre ∧
  Lifts event17_post event18_pre ∧
  Lifts event18_post event19_pre ∧
  Lifts event19_post event20_pre ∧
  Lifts event20_post event21_pre ∧
  Lifts event21_post event22_pre ∧
  Lifts event22_post event23_pre ∧
  Lifts event23_post event24_pre ∧
  Lifts event24_post event25_pre ∧
  Lifts event25_post event26_pre ∧
  Lifts event26_post event27_pre ∧
  Lifts event27_post event28_pre ∧
  Lifts event28_post event29_pre ∧
  Lifts event29_post event30_pre ∧
  Lifts event30_post event31_pre ∧
  Lifts event31_post event32_pre ∧
  Lifts event32_post event33_pre ∧
  Lifts event33_post event34_pre ∧
  Lifts event34_post event35_pre ∧
  Lifts event35_post event36_pre ∧
  Lifts event36_post event37_pre ∧
  Lifts event37_post event38_pre ∧
  Lifts event38_post event39_pre ∧
  Lifts event39_post event40_pre ∧
  Lifts event40_post event41_pre ∧
  Lifts event41_post event42_pre ∧
  Lifts event42_post event43_pre ∧
  Lifts event43_post event44_pre ∧
  Lifts event44_post event45_pre ∧
  Lifts event45_post event46_pre ∧
  Lifts event46_post event47_pre ∧
  Lifts event47_post event48_pre ∧
  Lifts event48_post event49_pre ∧
  Lifts event49_post event50_pre ∧
  Lifts event50_post event51_pre ∧
  Lifts event51_post event52_pre ∧
  Lifts event52_post event53_pre ∧
  Lifts event53_post event54_pre ∧
  Lifts event54_post event55_pre ∧
  Lifts event55_post event56_pre ∧
  Lifts event56_post event57_pre ∧
  Lifts event57_post event58_pre ∧
  Lifts event58_post event59_pre ∧
  Lifts event59_post event60_pre ∧
  Lifts event60_post event61_pre ∧
  Lifts event61_post event62_pre ∧
  Lifts event62_post event63_pre ∧
  Lifts event63_post event64_pre ∧
  Lifts event64_post event65_pre ∧
  Lifts event65_post event66_pre ∧
  Lifts event66_post event67_pre ∧
  Lifts event67_post event68_pre ∧
  Lifts event68_post event69_pre ∧
  Lifts event69_post event70_pre ∧
  Lifts event70_post event71_pre ∧
  Lifts event71_post event72_pre ∧
  Lifts event72_post event73_pre ∧
  Lifts event73_post event74_pre ∧
  Lifts event74_post event75_pre ∧
  Lifts event75_post event76_pre ∧
  Lifts event76_post event77_pre ∧
  Lifts event77_post event78_pre ∧
  Lifts event78_post event79_pre ∧
  Lifts event79_post event80_pre ∧
  Lifts event80_post event81_pre ∧
  Lifts event81_post event82_pre ∧
  Lifts event82_post event83_pre ∧
  Lifts event83_post event84_pre ∧
  Lifts event84_post event85_pre ∧
  Lifts event85_post event86_pre ∧
  Lifts event86_post event87_pre ∧
  Lifts event87_post event88_pre ∧
  Lifts event88_post event89_pre ∧
  Lifts event89_post event90_pre ∧
  Lifts event90_post event91_pre ∧
  Lifts event91_post event92_pre ∧
  Lifts event92_post event93_pre ∧
  Lifts event93_post event94_pre ∧
  Lifts event94_post event95_pre

theorem splice_reaches (h : regularIntervals) : Lifts event0_pre event95_pre := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94⟩ := h
  have p0 := (Lifts.trans wall0 r0)
  have p1 := p0.trans (Lifts.trans wall1 r1)
  have p2 := p1.trans (Lifts.trans wall2 r2)
  have p3 := p2.trans (Lifts.trans wall3 r3)
  have p4 := p3.trans (Lifts.trans wall4 r4)
  have p5 := p4.trans (Lifts.trans wall5 r5)
  have p6 := p5.trans (Lifts.trans wall6 r6)
  have p7 := p6.trans (Lifts.trans wall7 r7)
  have p8 := p7.trans (Lifts.trans wall8 r8)
  have p9 := p8.trans (Lifts.trans wall9 r9)
  have p10 := p9.trans (Lifts.trans wall10 r10)
  have p11 := p10.trans (Lifts.trans wall11 r11)
  have p12 := p11.trans (Lifts.trans wall12 r12)
  have p13 := p12.trans (Lifts.trans wall13 r13)
  have p14 := p13.trans (Lifts.trans wall14 r14)
  have p15 := p14.trans (Lifts.trans wall15 r15)
  have p16 := p15.trans (Lifts.trans wall16 r16)
  have p17 := p16.trans (Lifts.trans wall17 r17)
  have p18 := p17.trans (Lifts.trans wall18 r18)
  have p19 := p18.trans (Lifts.trans wall19 r19)
  have p20 := p19.trans (Lifts.trans wall20 r20)
  have p21 := p20.trans (Lifts.trans wall21 r21)
  have p22 := p21.trans (Lifts.trans wall22 r22)
  have p23 := p22.trans (Lifts.trans wall23 r23)
  have p24 := p23.trans (Lifts.trans wall24 r24)
  have p25 := p24.trans (Lifts.trans wall25 r25)
  have p26 := p25.trans (Lifts.trans wall26 r26)
  have p27 := p26.trans (Lifts.trans wall27 r27)
  have p28 := p27.trans (Lifts.trans wall28 r28)
  have p29 := p28.trans (Lifts.trans wall29 r29)
  have p30 := p29.trans (Lifts.trans wall30 r30)
  have p31 := p30.trans (Lifts.trans wall31 r31)
  have p32 := p31.trans (Lifts.trans wall32 r32)
  have p33 := p32.trans (Lifts.trans wall33 r33)
  have p34 := p33.trans (Lifts.trans wall34 r34)
  have p35 := p34.trans (Lifts.trans wall35 r35)
  have p36 := p35.trans (Lifts.trans wall36 r36)
  have p37 := p36.trans (Lifts.trans wall37 r37)
  have p38 := p37.trans (Lifts.trans wall38 r38)
  have p39 := p38.trans (Lifts.trans wall39 r39)
  have p40 := p39.trans (Lifts.trans wall40 r40)
  have p41 := p40.trans (Lifts.trans wall41 r41)
  have p42 := p41.trans (Lifts.trans wall42 r42)
  have p43 := p42.trans (Lifts.trans wall43 r43)
  have p44 := p43.trans (Lifts.trans wall44 r44)
  have p45 := p44.trans (Lifts.trans wall45 r45)
  have p46 := p45.trans (Lifts.trans wall46 r46)
  have p47 := p46.trans (Lifts.trans wall47 r47)
  have p48 := p47.trans (Lifts.trans wall48 r48)
  have p49 := p48.trans (Lifts.trans wall49 r49)
  have p50 := p49.trans (Lifts.trans wall50 r50)
  have p51 := p50.trans (Lifts.trans wall51 r51)
  have p52 := p51.trans (Lifts.trans wall52 r52)
  have p53 := p52.trans (Lifts.trans wall53 r53)
  have p54 := p53.trans (Lifts.trans wall54 r54)
  have p55 := p54.trans (Lifts.trans wall55 r55)
  have p56 := p55.trans (Lifts.trans wall56 r56)
  have p57 := p56.trans (Lifts.trans wall57 r57)
  have p58 := p57.trans (Lifts.trans wall58 r58)
  have p59 := p58.trans (Lifts.trans wall59 r59)
  have p60 := p59.trans (Lifts.trans wall60 r60)
  have p61 := p60.trans (Lifts.trans wall61 r61)
  have p62 := p61.trans (Lifts.trans wall62 r62)
  have p63 := p62.trans (Lifts.trans wall63 r63)
  have p64 := p63.trans (Lifts.trans wall64 r64)
  have p65 := p64.trans (Lifts.trans wall65 r65)
  have p66 := p65.trans (Lifts.trans wall66 r66)
  have p67 := p66.trans (Lifts.trans wall67 r67)
  have p68 := p67.trans (Lifts.trans wall68 r68)
  have p69 := p68.trans (Lifts.trans wall69 r69)
  have p70 := p69.trans (Lifts.trans wall70 r70)
  have p71 := p70.trans (Lifts.trans wall71 r71)
  have p72 := p71.trans (Lifts.trans wall72 r72)
  have p73 := p72.trans (Lifts.trans wall73 r73)
  have p74 := p73.trans (Lifts.trans wall74 r74)
  have p75 := p74.trans (Lifts.trans wall75 r75)
  have p76 := p75.trans (Lifts.trans wall76 r76)
  have p77 := p76.trans (Lifts.trans wall77 r77)
  have p78 := p77.trans (Lifts.trans wall78 r78)
  have p79 := p78.trans (Lifts.trans wall79 r79)
  have p80 := p79.trans (Lifts.trans wall80 r80)
  have p81 := p80.trans (Lifts.trans wall81 r81)
  have p82 := p81.trans (Lifts.trans wall82 r82)
  have p83 := p82.trans (Lifts.trans wall83 r83)
  have p84 := p83.trans (Lifts.trans wall84 r84)
  have p85 := p84.trans (Lifts.trans wall85 r85)
  have p86 := p85.trans (Lifts.trans wall86 r86)
  have p87 := p86.trans (Lifts.trans wall87 r87)
  have p88 := p87.trans (Lifts.trans wall88 r88)
  have p89 := p88.trans (Lifts.trans wall89 r89)
  have p90 := p89.trans (Lifts.trans wall90 r90)
  have p91 := p90.trans (Lifts.trans wall91 r91)
  have p92 := p91.trans (Lifts.trans wall92 r92)
  have p93 := p92.trans (Lifts.trans wall93 r93)
  have p94 := p93.trans (Lifts.trans wall94 r94)
  exact p94

theorem splice_halts (h : regularIntervals) : Halts sevenTM blankCfg := by
  obtain ⟨p,hp,a⟩ := splice_reaches h initTail initTail_ok
  exact (terminal_event95_halts hp).before (blank_to_event0_pre.trans a)
end Seven

end BusyBeaver.M_1RBHHH3RA2LA2RB_2LB3LA4LB4RA0RA.Splice
