# One-loop cleanup inventory (#345)

Run `python3 -I scripts/unused_inventory.py` on the Lean tree of 0717209. Optionally pass the CI head-sigs.txt path to check for explicit references in printed types. This does not inspect proof bodies.
The proposed review starts with `ctHandbag_partner_sum_eq_zero` and its `_anti` partner. Keep all entries pending Lean dependency verification and lead approval.

Roots include P5.1, P5.V, witness files, R.15c, P0b and names found in the P4.h15 ledger. Edges match short names in tagged source blocks. Overloads can hide candidates. Implicit arguments, tactics, generated names and missing ledger aliases can add false positives. Ranges run from docstring to the next tagged block and may include comments or scope endings. The review used Lean declaration bodies, so its 64,513 lines are a separate estimate.

The [readability review](review-2026-12-28-readability.md) assigns 3,576 exclusive lines to the two partner results. Preserve shared PartnerIdentity helpers. Check both roots and their exclusive dependencies together before deciding whether to retire the proofs.

3179 of 12049 indexed blocks flagged. 97 blocks in the tentative exclusive partner set.

- check covers 1678 blocks in 143 files
- work covers 541 blocks in 133 files
- leftover candidate covers 97 blocks in 14 files
- review covers 863 blocks in 150 files

| File under DISFact | Lines | Class | Reason |
|---|---|---|---|
| Graphs/BoostEquivariance.lean | 34–35, 39–45, 47–49, 51–53, 55–57, 59–65, 67–69, 71–73, 75–80, 89–97, 99–110, 112–120, 122–133, 135–142, 144–147, 149–157, 159–167, 169–179, 181–217, 219–223, 225–226, 228–230, 232–234, 236–239, 241–246, 248–253, 255–261, 264–267, 269–271, 273–281, 283–291, 298–301, 303–304, 305–307, 308–310, 311–313, 315–320, 357–372, 374–386, 388–398, 400–414, 416–441, 443–448, 455–458, 464–466, 468–474, 476–500, 502–515, 517–529, 531–534, 536–579, 581–604, 606–607, 609–616, 618–627, 629–636, 638–649 | check | PDF scaling and boost identities |
| Graphs/BoostScaling.lean | 22–23, 47–62, 64–67, 69–71, 73–77, 79–132, 134–145, 147–161, 163–180, 182–186, 188–220, 222–234, 236–242, 244–254, 256–259, 261–277, 279–307, 308–310, 312–330, 332–342, 344–349, 351–358, 370–374, 376–404, 406–410, 412–415, 417–423, 425–427, 429–438, 446–491, 493–501, 503–527, 529–534, 536–544, 546–549, 551–561, 563–570, 572–618, 620–657, 659–667, 669–673, 675–696, 698–701, 703–749, 751–766, 768–809, 811–835, 873–924, 926–946, 948–978, 980–1017, 1019–1035 | check | PDF scaling and boost identities |
| Graphs/PartonicPDFScaleless.lean | 90–115, 117–127, 129–145, 147–166, 168–181, 183–229, 231–243, 245–249, 251–255, 257–262, 264–335, 337–353, 355–371, 443–483, 497–521, 546–564, 584–603, 605–622, 624–639, 641–660, 749–756, 758–861, 863–903, 905–921, 923–951, 953–974, 976–995, 1006–1030, 1032–1049, 1051–1079, 1081–1091, 1093–1121, 1123–1139, 1141–1183, 1185–1219, 1221–1249, 1251–1277, 1279–1397, 1399–1451, 1453–1477, 1479–1490, 1492–1553, 1555–1571, 1573–1594, 1596–1693, 1695–1708, 1710–1765, 1767–1788, 1790–1806, 1808–1818, 1820–1832, 1834–1847, 1848–2003, 2005–2024, 2026–2039, 2041–2057, 2059–2080, 2082–2107, 2109–2227, 2229–2255, 2257–2322, 2324–2336, 2337–2465, 2467–2502, 2504–2534, 2536–2553 | check | PDF scaling and boost identities |
| Assembly/UVCancel.lean | 23–42, 44–58, 121–202, 283–340, 342–352, 353–389, 391–397, 399–412, 414–426, 428–459 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelAntiLeftInput.lean | 51–54 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelAntiLeftPre.lean | 375–384 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelCatEars.lean | 136–150, 152–163, 165–178, 180–215, 217–252, 254–262, 264–277, 279–292, 294–307, 309–327, 346–356, 568–577 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelCatEarsCtValue.lean | 39–83, 177–187, 189–199, 201–211, 213–223 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelCatEarsFamilies.lean | 189–204, 205–240, 241–267 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelCatEarsPower.lean | 18–31, 49–53, 55–63, 65–112, 139–157, 177–178, 244–248 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelCatEarsResidue.lean | 102–129, 158–171, 173–194, 196–214, 237–267 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelNonCt.lean | 132–145 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelRemainderSupport.lean | 16–18, 25–59 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelTwo.lean | 42–53, 55–92, 94–136, 138–158, 619–638, 672–678, 944–1039, 1041–1047, 1049–1117 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexFrameLine.lean | 172–183, 397–428 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeft.lean | 24–29, 31–47, 49–78, 80–97, 99–126, 128–150, 152–165, 167–182, 184–203, 205–211, 213–241, 243–258, 260–270, 272–329, 331–340, 342–373, 389–396, 410–417, 419–434, 436–442, 444–472, 474–486, 506–553, 555–563, 565–588, 590–603, 621–631, 633–652, 668–676, 678–689 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftA6Res.lean | 19–23, 25–34, 36–42, 44–49, 51–54, 56–79, 81–94, 96–102, 104–168 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftAntiS2.lean | 19–21, 23–25, 27–29, 31–47, 49–65, 67–75, 77–93, 95–106, 108–122, 123–152, 154–189 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftChain.lean | 64–68, 188–191, 196–199, 215–220, 222–239, 241–254, 268–282, 284–295, 296–320, 321–343, 345–362, 364–379, 381–403, 405–420, 423–439, 441–467, 469–480, 482–492, 494–503, 505–515 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftFactors.lean | 21–36, 38–46, 48–61, 107–188, 190–214, 235–246, 248–255 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftFlat.lean | 58–68, 70–77, 147–167, 169–188, 190–200, 211–225, 227–238, 311–332, 374–391, 401–412, 446–464, 466–495 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftFourA0.lean | 300–349 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftFourPre.lean | 298–321 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftFourTotal.lean | 308–328, 330–355 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftFree.lean | 24–34, 36–42, 44–51, 53–58, 60–66, 68–75, 77–80, 82–86, 88–100, 102–107, 109–119, 121–127, 129–136, 138–142, 144–153, 155–162, 164–183, 185–197, 199–212, 214–233, 235–252, 254–265, 267–273 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftHard.lean | 34–63, 65–88, 90–98, 99–139, 140–168, 195–207, 209–213, 215–221, 223–236, 238–247, 248–278, 279–316, 341–354, 355–379, 380–408, 410–429 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftKHAvg.lean | 21–32, 34–52, 54–112, 113–118, 120–124, 126–144, 146–150, 152–200, 202–207, 209–215, 217–224, 226–239, 241–253, 255–288, 290–329, 331–347, 349–359, 361–375, 377–387, 389–398, 400–412, 414–429, 431–463, 465–487, 489–496, 498–515, 517–549, 551–594 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftKHd.lean | 21–35, 37–41, 43–51, 53–71, 73–80, 82–110, 112–134, 136–265, 267–291 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftLF.lean | 24–27, 29–35, 37–58, 60–116, 122–132, 134–136, 138–170, 172–225, 227–250, 253–263 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftLimit.lean | 17–27, 29–47, 48–68, 70–91, 115–150, 152–184, 186–194, 196–207 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftMinus.lean | 20–26, 28–33, 35–39, 41–56, 58–80, 82–141, 143–149 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftNum.lean | 24–42, 44–62, 64–70, 72–74, 76–83, 86–94, 96–112, 114–143, 145–170, 172–194, 196–227, 229–245 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftPoly.lean | 17–18, 20–26, 28–31, 33–40, 42–47, 49–53, 55–60, 62–71, 73–80, 82–87, 89–98, 100–103, 105–118, 120–134, 136–151, 153–162, 164–170, 172–186, 192–194, 196–210 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftProduct.lean | 28–52, 54–79, 81–107, 108–135, 136–165, 167–180, 217–225 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftRem.lean | 20–22, 24–99, 101–104, 106–112 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftRemQ.lean | 21–28, 30–57 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftRouting.lean | 21–35, 37–46, 48–52, 54–61, 63–67, 69–75, 77–82, 84–87, 89–93, 95–98, 100–104, 106–109, 111–115, 117–120, 122–129, 131–136, 137–139, 141–144, 146–152, 154–157, 159–163, 165–169, 171–174, 176–180, 182–188, 190–194, 196–207, 209–213, 225–228, 267–270, 272–274, 276–279, 281–284, 286–290, 292–304, 306–310, 312–320, 322–329, 331–336, 338–354, 356–361, 373–386, 388–393, 395–418, 420–430 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftS2.lean | 17–55, 57–63, 65–75, 77–87, 89–95, 97–126, 128–140, 142–153 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexLeftScalar.lean | 56–65, 86–94, 96–105, 107–173, 174–241, 242–268, 269–297, 299–338, 340–378, 422–434, 436–470, 472–483, 485–489, 541–566 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexRight.lean | 47–61, 63–89, 101–147, 149–171, 189–197, 199–217 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexRightFactors.lean | 18–31, 50–130, 132–145 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexRightFlat.lean | 42–52, 132–148, 158–169, 204–223, 257–275, 277–304 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexRightHard.lean | 20–58, 59–96, 97–127, 128–158, 183–196, 220–230, 232–239, 241–262 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexRightLimit.lean | 19–43, 67–102, 104–138 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexRightProduct.lean | 17–46, 47–77, 78–103, 105–120 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexRightRouting.lean | 20–29, 31–38, 40–46, 48–51, 53–56, 58–61, 63–67, 69–76, 78–80, 82–88, 90–94, 96–99, 101–107, 109–121, 123–130, 183–185, 187–190, 192–208, 210–217, 219–235, 242–257, 259–286 | check | UV cancellations and their supporting identities |
| Assembly/UVCancelVertexRightScalar.lean | 37–45, 66–74, 76–87 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsCauchyHolder.lean | 16–17, 19–21, 23–28, 30–35, 37–39, 41–45, 47–81, 83–95, 97–98, 100–102, 104–112, 114–116, 118–134, 136–160, 162–165, 167–173, 175–208, 210–215, 217–222, 224–270, 272–280 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsChange.lean | 421–424, 426–429, 434–435, 437–438, 440–441, 527–574, 576–623, 625–672, 674–721, 723–769, 771–817, 819–865, 867–913, 945–958, 960–973, 975–988, 990–1005 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsClosedLoop.lean | 125–144, 158–179, 200–211, 232–249 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsCoeffR0.lean | 32–34, 36–47, 49–69, 71–74, 76–87, 89–91, 93–95, 97–100, 102–105, 107–114, 116–125, 127–134, 136–142, 144–154, 156–164, 166–172, 174–180, 182–208 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsCtCurrentRegroup.lean | 19–21 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsCtFG.lean | 77–102, 207–221, 290–304, 332–357, 359–372, 374–387, 389–391, 393–412, 414–439, 441–454, 456–470, 472–474, 476–495, 497–522, 524–537, 539–553, 555–557, 559–578, 580–605, 607–620, 622–636, 638–640, 642–663 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsCtFGDCT.lean | 21–60, 62–74, 91–140 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsCtFGHint.lean | 30–36, 101–104, 106–119, 121–128, 130–156, 158–174 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsCtFGHintChain.lean | 52–65, 67–86, 131–136, 138–148, 150–168, 170–198, 200–221 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsCtFGScale.lean | 20–35, 37–73, 75–88, 90–92, 94–97, 99–102, 104–107, 113–134, 136–139, 141–145, 147–152, 154–159, 161–177, 179–210, 212–237, 239–261, 263–278, 280–314 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsCtRegroup.lean | 267–273, 288–302 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsCtTreeForm.lean | 143–178 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsCut.lean | 31–35, 37–42, 52–135, 182–218, 220–286, 297–328, 330–340, 342–352, 354–364, 366–378 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsCutRelabel.lean | 26–29, 88–103, 104–194 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsFreeLoop.lean | 30–61, 63–66, 68–78, 80–110, 112–116, 118–130, 132–163, 165–197, 258–289 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsFurry.lean | 34–40, 42–52, 54–60, 62–72, 74–83, 85–96, 98–101, 103–104, 106–109, 111–116, 118–124, 126–129, 131–138, 140–145, 147–158, 160–165, 167–170, 172–178, 180–191, 193–195, 197–199, 201–224, 226–240, 242–252, 254–257, 259–262, 264–274, 276–294, 331–373 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsHolderDecay.lean | 89–103, 175–187, 189–207, 209–215, 217–232, 234–252 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsLonePole.lean | 40–48, 50–60, 62–66, 68–71, 82–87, 96–109, 111–127 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsN1Eta.lean | 533–548 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsN1EtaBlob.lean | 29–37, 39–59 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsN1EtaFrame.lean | 77–81, 83–88 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsN1TargetMeas.lean | 21–31, 33–104, 117–139, 141–158, 160–194 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsN1TargetRouting.lean | 62–108, 110–141, 208–227, 229–255, 322–341, 343–371 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsN1Tree.lean | 60–65, 81–89 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsOrdinary.lean | 93–139, 261–307 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsOrdinaryClassify.lean | 155–254 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsPolePart.lean | 16–17, 19–23, 25–28, 30–35, 59–65, 67–78, 80–82, 84–100, 102–105, 107–147, 149–177, 179–199 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsRelabelCut.lean | 20–70, 72–77, 79–129, 131–136, 138–188, 190–195, 197–247, 249–256 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsRelabelFG.lean | 123–172, 174–223, 225–274, 276–327 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsSigmaCont.lean | 25–28, 30–37, 39–52, 54–78, 80–108, 110–112, 114–118, 120–135, 137–168, 170–204, 206–219, 221–242, 244–248, 250–268, 270–293, 295–320, 322–363, 365–367, 369–372, 374–379, 381–498, 500–532, 534–556 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsSigmaContRpow.lean | 16–28, 30–53, 55–73, 75–88, 90–128, 130–246, 248–278, 280–303 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsSplitR0.lean | 26–38, 40–47, 49–65, 67–78, 80–86, 88–119, 121–132, 134–155, 157–176, 178–188, 189–258, 260–288, 290–294, 296–303, 305–309, 311–322, 324–341, 343–383, 385–391, 393–413 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsSplitR2.lean | 28–40, 42–51, 53–84, 86–108, 110–132, 133–202, 204–232, 234–238, 240–247, 249–253, 255–272, 274–308, 310–316, 318–329 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsSplitR2Four.lean | 22–28, 30–40, 42–47, 49–54, 56–143 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsSplitR2Label.lean | 38–61, 73–94, 96–97, 99–101, 103–108, 110–119, 121–130, 132–137, 139–150, 152–156, 158–189, 191–202, 204–207, 209–226, 234–237, 239–254, 256–280, 282–298, 300–314, 316–321, 323–373, 375–402, 404–412, 414–420, 422–424, 426–467, 469–485, 487–503, 505–519, 521–526, 528–578, 580–607, 609–650, 652–667 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsSplitR2MC.lean | 64–72, 74–85, 87–114, 116–136, 138–187, 189–224, 226–247, 249–275 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsSplitR2Meas.lean | 35–36, 38–40, 42–43, 45–49, 51–55, 57–61, 63–73, 75–85, 87–96, 98–107, 109–120, 141–170, 172–180, 182–213, 215–226, 228–256, 258–260, 262–275, 277–297, 299–315, 317–348, 732–739, 741–786, 788–797, 799–812, 814–833, 835–844, 846–863, 865–874, 876–896 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsSplitR2Poly.lean | 21–38, 40–63, 65–85, 87–95, 97–120, 122–137, 138–234, 236–263, 265–285 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsSplitR2Relabel.lean | 26–57, 137–145, 147–169, 171–179, 181–216, 218–231, 233–264, 266–299, 357–393, 460–479, 481–506, 508–534 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsSplitR2Unif.lean | 72–85, 87–91, 93–95, 97–121, 123–128, 130–134, 136–147, 149–182, 184–225, 227–251, 253–270, 272–282, 284–302, 304–332, 334–370, 372–409, 411–427, 429–448 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsTreeBridge.lean | 66–74 | check | UV cancellations and their supporting identities |
| Assembly/UVCatEarsTreeSum.lean | 101–116, 118–127, 129–142, 260–272, 489–512 | check | UV cancellations and their supporting identities |
| Assembly/UVClassifyLabel.lean | 249–279, 281–315, 317–351, 353–387, 389–423, 425–459, 461–495, 497–531, 533–567, 569–603, 605–639, 641–675 | check | UV cancellations and their supporting identities |
| Assembly/UVClassifyShape.lean | 436–535 | check | UV cancellations and their supporting identities |
| Assembly/UVSkeleton.lean | 95–134, 211–250, 305–328, 359–384, 386–404, 406–444 | check | UV cancellations and their supporting identities |
| Assembly/UVSkeletonQ.lean | 33–34, 36–37, 39–40, 42–43 | check | UV cancellations and their supporting identities |
| Assembly/UVStruckCtGraph.lean | 65–70 | check | UV cancellations and their supporting identities |
| Assembly/UVStruckForm.lean | 43–50 | check | UV cancellations and their supporting identities |
| Assembly/UVVertexRightInput.lean | 127–129 | check | UV cancellations and their supporting identities |
| Assembly/UVVertexRightPre.lean | 777–790 | check | UV cancellations and their supporting identities |
| Assembly/UVVertexRightRoute.lean | 16–26 | check | UV cancellations and their supporting identities |
| Assembly/UVVertexTreeColorRest.lean | 18–33, 35–44, 46–56, 58–68, 94–136, 138–170, 172–194, 196–221, 223–238, 240–249, 251–261, 263–273, 275–278, 280–297, 299–340, 342–374, 376–398, 400–425, 427–442, 444–453, 455–465, 467–477, 503–544, 546–578, 580–602, 604–629 | check | UV cancellations and their supporting identities |
| DimReg/FeynmanE1.lean | 515–542 | check | dimensional continuation and split integrals |
| DimReg/FeynmanE1Limit.lean | 21–43, 123–126, 128–139, 141–145, 147–164, 166–181, 183–237, 239–248, 250–270 | check | dimensional continuation and split integrals |
| DimReg/FeynmanGeneral.lean | 173–177, 438–441, 450–456, 481–488, 490–553, 555–569 | check | dimensional continuation and split integrals |
| DimReg/OpenTasks.lean | 40–48, 50–58, 60–70, 72–86, 88–102, 104–114 | check | dimensional continuation and split integrals |
| DimReg/RadialProduct.lean | 211–215, 217–218, 220–224, 233–238, 240–262, 264–308, 310–347, 364–369, 371–378, 380–420, 531–576, 578–604, 606–647, 649–676, 678–703, 705–708, 710–721, 723–741, 743–772, 774–778, 780–794, 796–818, 820–831, 833–848, 850–869, 871–906, 908–927 | check | dimensional continuation and split integrals |
| DimReg/SplitBubble.lean | 16–18, 20–21, 23–25, 27–29, 31–33, 35–37, 39–43, 45–56, 58–60, 62–67, 69–103, 105–116, 118–125, 127–151, 153–182, 184–190, 192–318 | check | dimensional continuation and split integrals |
| DimReg/SplitBubbleLine.lean | 29–30, 32–33, 35–36, 38–41, 43–44, 46–48, 50–52, 54–60, 62–65, 67–74, 76–86, 88–98, 100–112, 114–148, 150–155, 157–174, 176–178, 180–182, 184–212, 214–231, 233–260, 262–266, 268–286, 288–301, 303–314, 316–349, 351–382, 384–388, 390–404, 406–416, 418–445, 447–500, 502–504, 506–508, 510–512, 514–518, 520–524, 526–534, 536–541, 543–552, 554–559, 561–563, 565–573, 575–599, 601–605, 607–658, 660–698, 700–735, 737–746, 748–767, 769–785, 787–804, 806–818, 820–896 | check | dimensional continuation and split integrals |
| DimReg/SplitDR.lean | 33–40, 433–450 | check | dimensional continuation and split integrals |
| DimReg/SplitHardLoop.lean | 295–299, 321–338, 375–381, 427–488, 501–547, 549–554, 556–566, 568–573, 575–582, 584–600, 602–676, 678–681, 683–687, 689–701, 703–713, 715–719, 721–728, 730–746, 765–787, 789–791, 793–796, 798–804, 806–813, 815–841, 843–851, 853–876, 878–1010, 1012–1041, 1043–1056 | check | dimensional continuation and split integrals |
| DimReg/SplitHardLoopLebesgue.lean | 24–73, 75–144 | check | dimensional continuation and split integrals |
| DimReg/SplitIsotropic.lean | 25–40, 42–58, 76–89, 91–106, 108–155, 157–167, 169–187, 203–212, 214–232, 234–266, 268–333, 344–351, 353–365, 410–421, 437–466, 468–470, 472–474, 476–479, 481–496, 498–515, 517–548, 550–558, 560–567, 569–595, 597–617, 619–632, 634–652 | check | dimensional continuation and split integrals |
| DimReg/SplitLebesgue.lean | 19–41, 43–45, 47–49, 51–94, 96–110, 147–157, 159–209 | check | dimensional continuation and split integrals |
| DimReg/SplitMassive.lean | 132–148, 150–177, 179–193, 195–209, 218–249, 251–262, 264–270 | check | dimensional continuation and split integrals |
| DimReg/SplitUVTerms.lean | 58–64, 70–76, 109–122, 124–127, 129–159 | check | dimensional continuation and split integrals |
| Assembly/BornCatEarsLimit.lean | 19–20, 22–26, 28–29, 31–32, 34–35, 37–39, 41–44, 46–48, 50–52, 54–56, 58–60, 62–64, 66–77, 79–94, 96–121, 123–134, 136–172, 174–186, 188–210, 212–215, 217–247, 249–257, 259–305, 307–329, 331–333, 335–348, 350–368, 370–415, 417–471, 473–521, 522–590, 592–628, 630–661, 663–700 | check | independent normalization or measure check |
| Assembly/BornCheckAssembly.lean | 19–28, 29–86, 88–100, 102–105, 107–110, 112–117, 119–146, 161–175, 177–218 | check | independent normalization or measure check |
| Assembly/BornCheckLimit.lean | 17–43 | check | independent normalization or measure check |
| Assembly/BornClassifyCatEars.lean | 21–33, 35–181 | check | independent normalization or measure check |
| Assembly/BornHandbagLimit.lean | 18–23, 25–56, 58–140, 142–144, 146–151, 153–156, 158–176, 178–193, 195–216, 218–225, 227–237, 239–307, 309–337 | check | independent normalization or measure check |
| Assembly/BornHandbagLimitCore.lean | 18–19, 21–25, 27–31, 33–42, 44–89, 91–99, 101–112, 114–122, 124–174, 176–177, 179–184, 186–188, 190–195, 197–247, 249–302, 304–363, 365–367, 369–408, 410–499 | check | independent normalization or measure check |
| DimReg/BubbleDeriv.lean | 24–30, 42–96, 98–119, 120–207, 209–235, 237–249, 251–263 | check | independent normalization or measure check |
| DimReg/BubbleDeriv2.lean | 19–34, 36–47, 49–57, 59–108, 110–125 | check | independent normalization or measure check |
| DimReg/BubbleIBP.lean | 25–28, 30–34, 36–41, 43–59, 61–90, 92–107, 109–125, 127–149, 151–161, 163–200, 202–207, 209–216, 218–226, 228–236, 238–251, 253–266, 268–313 | check | independent normalization or measure check |
| DimReg/BubbleIBPCore.lean | 21–47, 49–69, 71–82, 84–94, 96–106, 108–137, 139–165, 166–309, 311–375 | check | independent normalization or measure check |
| DimReg/BubbleIBPGeneral.lean | 22–23, 25–29, 31–39, 41–49, 51–56, 58–68, 70–80, 82–93, 95–101, 103–113, 115–124, 126–130, 132–154, 156–175, 177–198, 200–221, 223–240, 242–245, 247–256, 258–267, 269–276, 278–287, 289–310, 312–329, 331–349, 351–371, 373–403, 405–409, 411–423, 425–442, 444–473, 475–501, 503–521, 523–539, 541–561, 563–594, 596–607, 609–641, 643–647, 649–653, 655–671, 673–686, 688–701, 703–725, 727–771, 773–820, 822–868 | check | independent normalization or measure check |
| DimReg/LebesgueProof.lean | 19–23, 25–41, 43–62, 64–68, 70–123, 125–170, 172–183, 185–208, 210–220, 222–233 | check | independent normalization or measure check |
| DimReg/LebesgueProofCrit.lean | 23–67, 69–157, 159–182, 184–202, 204–285 | check | independent normalization or measure check |
| DimReg/LebesgueProofDecay.lean | 16–29 | check | independent normalization or measure check |
| DimReg/LebesgueProofIR.lean | 28–34, 36–44, 62–70, 72–90, 92–103, 105–113, 115–143, 145–167, 169–191 | check | independent normalization or measure check |
| DimReg/LebesgueProofInf.lean | 32–34, 36–38, 49–54, 56–73, 75–82, 84–95, 137–140, 145–150, 165–170, 202–205, 207–210, 283–295 | check | independent normalization or measure check |
| DimReg/LebesgueProofInfGen.lean | 21–69, 71–77, 79–89, 91–108, 110–119, 121–133, 135–160, 162–175, 177–186, 188–272, 274–280, 282–290, 292–304 | check | independent normalization or measure check |
| DimReg/LebesgueProofLimit.lean | 25–35, 37–42, 44–49, 51–66, 68–75, 77–96, 98–107, 109–121, 123–128, 130–145, 147–161, 163–221, 223–261, 263–277, 285–324 | check | independent normalization or measure check |
| DimReg/LebesgueProofMargin.lean | 18–33, 35–93, 95–206, 207–240 | check | independent normalization or measure check |
| DimReg/LebesgueProofOuter.lean | 26–27, 29–68, 82–112, 151–166, 168–169, 171–181, 183–210, 212–215, 217–221, 223–278, 280–325, 327–351, 353–439, 441–460, 462–541, 543–582, 584–602 | check | independent normalization or measure check |
| DimReg/LebesgueProofTail.lean | 50–53, 92–95, 97–101, 103–202, 204–245, 247–278, 316–320, 376–384, 386–432, 434–553, 555–568, 570–579, 581–588, 590–602 | check | independent normalization or measure check |
| DimReg/MasslessBubbleProof.lean | 18–27, 29–41 | check | independent normalization or measure check |
| DimReg/OpenTasks.lean | 116–129, 143–158 | check | independent normalization or measure check |
| DimReg/SplitHardLoopLebesgue.lean | 146–291 | check | independent normalization or measure check |
| DimReg/SplitLebesgue.lean | 112–145, 211–333 | check | independent normalization or measure check |
| Graphs/BornCheck.lean | 82–98, 100–109, 111–126, 213–225, 227–240, 242–258 | check | independent normalization or measure check |
| Graphs/LegSymmetry.lean | 14–19, 21–26, 28–35, 37–50, 52–58, 60–72, 74–84, 86–101, 103–132, 134–146, 148–173, 175–181, 183–198, 200–221, 223–228, 230–233, 235–238, 240–245, 247–275, 277–282, 284–349, 351–354, 356–370, 372–387, 389–402, 404–412, 414–559 | check | model, permutation or colour consistency |
| Graphs/Model/Rules.lean | 60–66, 87–92, 94–96, 115–127, 129–134, 136–146, 157–167 | check | model, permutation or colour consistency |
| Graphs/Model/RulesConj.lean | 21–31, 33–41, 43–55 | check | model, permutation or colour consistency |
| Graphs/Model/SM.lean | 49–52, 54–55, 57–58, 71–73, 116–120, 122–124, 126–130, 132–134, 136–140, 142–144, 156–160, 162–164, 166–170, 172–174, 176–180, 182–184, 186–190, 192–194, 196–200, 202–204, 206–210, 212–214, 216–220, 222–224, 226–230, 232–236, 238–240, 242–243, 245–247, 249–250, 252–254, 256–257, 259–261, 263–264, 266–268, 270–271, 273–275, 277–278, 280–282, 284–285, 287–289, 291–292, 294–296, 298–301, 309–310, 312–313, 315–316, 318–319, 337–340, 342–343, 345–353 | check | model, permutation or colour consistency |
| Graphs/Model/SMChecks.lean | 27–33, 38–40, 42–44, 46–47, 49–57, 59–75, 77–85, 87–94, 96–101, 103–112, 114–117, 119–123, 125–127, 129–139, 141–147, 149–163, 165–183 | check | model, permutation or colour consistency |
| Graphs/Model/SMChecksExtra.lean | 19–21, 23–27, 29–37, 39–47, 49–72 | check | model, permutation or colour consistency |
| Graphs/OneGluonColor.lean | 26–28, 30–34, 35–39, 41–53, 54–73, 75–132, 134–138, 140–148, 150–178, 188–190, 192–194, 196–199, 201–204, 206–209, 211–220, 222–227, 229–254, 256–258, 260–263, 271–277, 279–284, 286–296, 298–345, 347–411, 413–424, 426–442, 444–448, 450–550 | check | model, permutation or colour consistency |
| Assembly/FactorizeRemainder.lean | 778–885 | leftover candidate | R.15a.3.p2j, lead decision pending |
| Assembly/FactorizeRemainder.lean | 887–981 | leftover candidate | R.15a.3.p2m, lead decision pending |
| Assembly/PartnerIdentityAnti.lean | 187–197, 199–209, 321–335, 337–355 | leftover candidate | only partner-family references found |
| Assembly/PartnerIdentityAntiBare.lean | 65–68, 70–122, 124–163, 165–172, 174–194, 196–248, 250–289, 291–299, 301–321, 386–416, 418–479, 481–504, 540–570, 572–633, 635–662 | leftover candidate | only partner-family references found |
| Assembly/PartnerIdentityAntiLift.lean | 597–614, 616–637 | leftover candidate | only partner-family references found |
| Assembly/PartnerIdentityAntiProjectedCompare.lean | 106–126, 128–149, 151–236, 318–338, 340–361, 363–452 | leftover candidate | only partner-family references found |
| Assembly/PartnerIdentityAntiProjectedHi.lean | 363–428, 430–501 | leftover candidate | only partner-family references found |
| Assembly/PartnerIdentityAntiProjectedLimit.lean | 14–16, 30–41, 43–56, 94–125, 127–224, 225–290, 292–335, 349–360, 362–375, 413–444, 446–543, 544–609, 611–658 | leftover candidate | only partner-family references found |
| Assembly/PartnerIdentityIntegrable.lean | 576–607, 609–638, 650–669 | leftover candidate | only partner-family references found |
| Assembly/PartnerIdentityLift.lean | 626–646, 648–672 | leftover candidate | only partner-family references found |
| Assembly/PartnerIdentityLimit.lean | 19–22, 24–46, 48–56, 58–67, 69–92, 94–115, 142–147, 149–160, 162–173, 175–218, 220–242, 244–300, 302–357, 359–385, 387–413, 415–424, 426–457 | leftover candidate | only partner-family references found |
| Assembly/PartnerIdentityMomenta.lean | 399–447, 449–495, 497–536, 538–575, 605–614, 616–649 | leftover candidate | only partner-family references found |
| Assembly/PartnerIdentityProjectedHi.lean | 350–418, 420–494 | leftover candidate | only partner-family references found |
| Assembly/PartnerIdentityProjectedLimit.lean | 32–41, 43–58, 97–128, 269–352, 354–437, 439–490, 492–498, 500–516, 518–525, 527–565, 567–597, 599–608, 610–708, 722–731, 733–748, 787–818, 820–918, 920–971, 973–989, 991–1034, 1036–1083 | leftover candidate | only partner-family references found |
| Assembly/PartnerIdentityRegions.lean | 335–348, 350–363 | leftover candidate | only partner-family references found |
| Assembly/BornSubtraction.lean | 16–29, 64–88 | review | no explicit caller, check attributes and downstream use |
| Assembly/Coefficient.lean | 175–191 | review | no explicit caller, check attributes and downstream use |
| Assembly/CoefficientInduction.lean | 31–46, 84–91, 93–101, 103–111, 140–154 | review | no explicit caller, check attributes and downstream use |
| Assembly/CtClassify.lean | 294–314 | review | no explicit caller, check attributes and downstream use |
| Assembly/CtGraphs.lean | 348–364 | review | no explicit caller, check attributes and downstream use |
| Assembly/CtGraphsRegroup.lean | 133–168, 170–188 | review | no explicit caller, check attributes and downstream use |
| Assembly/CtHandbagRelabelApprox.lean | 245–248 | review | no explicit caller, check attributes and downstream use |
| Assembly/CtKeep.lean | 75–81 | review | no explicit caller, check attributes and downstream use |
| Assembly/FactorizeRemainder.lean | 159–165, 381–399, 625–631, 657–704 | review | no explicit caller, check attributes and downstream use |
| Assembly/FermionOrderWellFormed.lean | 396–403, 405–414 | review | no explicit caller, check attributes and downstream use |
| Assembly/LinePoles.lean | 116–125, 127–131, 133–147, 149–191 | review | no explicit caller, check attributes and downstream use |
| Assembly/MatchingSplit.lean | 57–86, 88–109, 111–121 | review | no explicit caller, check attributes and downstream use |
| Assembly/OddOrder.lean | 8–17, 32–44 | review | no explicit caller, check attributes and downstream use |
| Assembly/OrderTwoLadderNest.lean | 91–149 | review | no explicit caller, check attributes and downstream use |
| Assembly/PartnerIdentity.lean | 124–137 | review | no explicit caller, check attributes and downstream use |
| Assembly/PartnerIdentityAnti.lean | 175–179, 181–185 | review | no explicit caller, check attributes and downstream use |
| Assembly/PartnerIdentityAntiChain.lean | 334–362, 363–386 | review | no explicit caller, check attributes and downstream use |
| Assembly/PartnerIdentityChain.lean | 146–163, 308–329 | review | no explicit caller, check attributes and downstream use |
| Assembly/PartnerIdentityIntegrable.lean | 220–234 | review | no explicit caller, check attributes and downstream use |
| Assembly/PartnerIdentityMomenta.lean | 591–603 | review | no explicit caller, check attributes and downstream use |
| Assembly/PartnerIdentityProjected.lean | 219–225 | review | no explicit caller, check attributes and downstream use |
| Assembly/PartnerIdentityProjectedHi.lean | 318–333 | review | no explicit caller, check attributes and downstream use |
| Assembly/PartnerIdentityProjectedR.lean | 48–54, 728–808, 881–965 | review | no explicit caller, check attributes and downstream use |
| Assembly/PartnerIdentityRegions.lean | 271–296, 455–462, 464–478, 480–496 | review | no explicit caller, check attributes and downstream use |
| Assembly/PartnerIdentityRegroup.lean | 214–221, 223–235 | review | no explicit caller, check attributes and downstream use |
| Assembly/PartnerIdentityValues.lean | 158–180, 330–355 | review | no explicit caller, check attributes and downstream use |
| Assembly/PartonicTwoLoop.lean | 34–53 | review | no explicit caller, check attributes and downstream use |
| Assembly/PdfChainGluon.lean | 61–67, 145–164 | review | no explicit caller, check attributes and downstream use |
| Assembly/PdfTwoEmission.lean | 174–177, 246–249, 251–254, 256–259, 261–267, 269–276, 306–326, 328–347, 385–401, 403–487 | review | no explicit caller, check attributes and downstream use |
| Assembly/QuarkLoopsRelabel.lean | 196–204 | review | no explicit caller, check attributes and downstream use |
| Assembly/RelabelFlat.lean | 51–52, 58–63 | review | no explicit caller, check attributes and downstream use |
| Assembly/RelabelGluon.lean | 24–26, 28–30 | review | no explicit caller, check attributes and downstream use |
| Assembly/RelabelRemainder.lean | 70–84, 104–114 | review | no explicit caller, check attributes and downstream use |
| Assembly/RelabelRemainderRoute.lean | 26–83 | review | no explicit caller, check attributes and downstream use |
| Assembly/RelabelTerm.lean | 543–569 | review | no explicit caller, check attributes and downstream use |
| Assembly/RemainderPieces.lean | 45–47, 88–102, 104–113, 115–133, 135–147 | review | no explicit caller, check attributes and downstream use |
| Assembly/RouteChange.lean | 149–169, 289–305, 307–322, 324–340, 342–361 | review | no explicit caller, check attributes and downstream use |
| Assembly/RouteClass.lean | 152–194 | review | no explicit caller, check attributes and downstream use |
| Assembly/RouteClassLimit.lean | 64–69, 90–104, 106–137 | review | no explicit caller, check attributes and downstream use |
| Assembly/RouteClassRight.lean | 119–158 | review | no explicit caller, check attributes and downstream use |
| Assembly/RouteTransport.lean | 111–115 | review | no explicit caller, check attributes and downstream use |
| Assembly/RouteTree.lean | 311–331, 333–356 | review | no explicit caller, check attributes and downstream use |
| Assembly/StruckLineCheck.lean | 79–117 | review | no explicit caller, check attributes and downstream use |
| Assembly/TwoLoopLimit.lean | 21–49, 65–90 | review | no explicit caller, check attributes and downstream use |
| Assembly/VertexClassRegroup.lean | 193–210, 313–326 | review | no explicit caller, check attributes and downstream use |
| DimReg/ComplexMass.lean | 51–53, 674–686, 688–695, 711–715, 760–782 | review | no explicit caller, check attributes and downstream use |
| DimReg/Continuation.lean | 108–110 | review | no explicit caller, check attributes and downstream use |
| DimReg/Endpoint.lean | 184–198 | review | no explicit caller, check attributes and downstream use |
| DimReg/EndpointBeta.lean | 240–257 | review | no explicit caller, check attributes and downstream use |
| DimReg/FeynmanParam.lean | 71–90 | review | no explicit caller, check attributes and downstream use |
| DimReg/LimitCont.lean | 123–130, 138–153 | review | no explicit caller, check attributes and downstream use |
| DimReg/MasterIntegrals.lean | 216–229, 231–248, 250–273, 275–287 | review | no explicit caller, check attributes and downstream use |
| DimReg/Radial.lean | 259–277 | review | no explicit caller, check attributes and downstream use |
| DimReg/Sphere.lean | 78–86, 88–95, 97–107 | review | no explicit caller, check attributes and downstream use |
| DimReg/UVSubtraction.lean | 64–70, 72–101, 103–121 | review | no explicit caller, check attributes and downstream use |
| Examples/B12Report.lean | 19–29 | review | no explicit caller, check attributes and downstream use |
| Foundations/Color.lean | 421–433 | review | no explicit caller, check attributes and downstream use |
| Foundations/ColorSU3.lean | 185–187, 250–256, 269–272, 274–278, 280–289 | review | no explicit caller, check attributes and downstream use |
| Foundations/Contour.lean | 316–339 | review | no explicit caller, check attributes and downstream use |
| Foundations/Dirac.lean | 23–26, 350–390 | review | no explicit caller, check attributes and downstream use |
| Foundations/DiracModelD.lean | 143–146, 155–162 | review | no explicit caller, check attributes and downstream use |
| Foundations/LightCone.lean | 37–42, 68–69, 71–77 | review | no explicit caller, check attributes and downstream use |
| Foundations/Minkowski.lean | 26–28, 30–32, 34–40 | review | no explicit caller, check attributes and downstream use |
| Graphs/B58Check.lean | 10–122 | review | no explicit caller, check attributes and downstream use |
| Graphs/BornCheck.lean | 26–40, 42–52, 146–156, 158–179, 195–202, 204–211 | review | no explicit caller, check attributes and downstream use |
| Graphs/BridgeGggExample.lean | 135–147 | review | no explicit caller, check attributes and downstream use |
| Graphs/BridgeGggShape.lean | 549–562 | review | no explicit caller, check attributes and downstream use |
| Graphs/CDR.lean | 270–342, 394–403, 414–438, 452–454, 483–549 | review | no explicit caller, check attributes and downstream use |
| Graphs/CDREps.lean | 99–105, 107–138 | review | no explicit caller, check attributes and downstream use |
| Graphs/CDREpsMoments.lean | 49–74 | review | no explicit caller, check attributes and downstream use |
| Graphs/FermionChain.lean | 105–109, 111–115, 117–124, 126–137, 210–213, 215–217, 219–222, 224–229, 231–235, 237–245, 255–263, 276–287, 289–300 | review | no explicit caller, check attributes and downstream use |
| Graphs/FermionOrder.lean | 20–49, 655–668 | review | no explicit caller, check attributes and downstream use |
| Graphs/GggChainDCheck.lean | 17–25, 27–43 | review | no explicit caller, check attributes and downstream use |
| Graphs/GraphExpr.lean | 77–85, 1034–1037, 1110–1113, 1173–1176, 1235–1238, 1562–1572, 1590–1593, 1779–1781, 1796–1799, 2431–2464, 2618–2623, 2631–2636, 2778–2780, 2782–2784, 2844–2849, 2851–2855, 3155–3171, 3193–3206, 3497–3511, 3603–3626, 4928–4933, 5131–5217, 5264–5306, 5308–5322, 5571–5577, 6208–6216, 6219–6225, 6227–6232, 6234–6251 | review | no explicit caller, check attributes and downstream use |
| Graphs/GraphExprExamples.lean | 18–20, 22–25, 27–31, 33–44, 102–105, 107–149, 151–157, 159–167, 169–176, 178–186, 188–192, 194–203, 259–262, 264–268, 309–312, 314–318, 320–324, 348–360 | review | no explicit caller, check attributes and downstream use |
| Graphs/HardLoopValue.lean | 22–37, 39–58, 73–103 | review | no explicit caller, check attributes and downstream use |
| Graphs/LightFront.lean | 50–53, 66–74 | review | no explicit caller, check attributes and downstream use |
| Graphs/LightFrontMinus.lean | 292–305 | review | no explicit caller, check attributes and downstream use |
| Graphs/MultiChainD.lean | 49–56 | review | no explicit caller, check attributes and downstream use |
| Graphs/MultiChainDExamples.lean | 21–25, 27–36, 38–42, 61–71, 73–82 | review | no explicit caller, check attributes and downstream use |
| Graphs/OfMatrix.lean | 101–108, 121–137 | review | no explicit caller, check attributes and downstream use |
| Graphs/OpenTasks.lean | 55–78, 111–120, 149–168, 170–187, 189–208 | review | no explicit caller, check attributes and downstream use |
| Graphs/PairChainD.lean | 43–45 | review | no explicit caller, check attributes and downstream use |
| Graphs/PairChainNest.lean | 48–57 | review | no explicit caller, check attributes and downstream use |
| Graphs/PairChainNestExamples.lean | 141–170 | review | no explicit caller, check attributes and downstream use |
| Graphs/PairFlow.lean | 54–74, 76–94, 96–111, 113–128 | review | no explicit caller, check attributes and downstream use |
| Graphs/PairFlowExamples.lean | 56–93 | review | no explicit caller, check attributes and downstream use |
| Graphs/PartonicAgreement.lean | 13–24, 47–93, 117–172 | review | no explicit caller, check attributes and downstream use |
| Graphs/PartonicEval.lean | 72–80, 147–153 | review | no explicit caller, check attributes and downstream use |
| Graphs/PartonicExpansion.lean | 448–471, 473–511 | review | no explicit caller, check attributes and downstream use |
| Graphs/PartonicRealZ.lean | 623–630 | review | no explicit caller, check attributes and downstream use |
| Graphs/QuarkReturns.lean | 159–166 | review | no explicit caller, check attributes and downstream use |
| Graphs/RelabelValue.lean | 282–285, 341–346, 552–580, 713–723, 736–741 | review | no explicit caller, check attributes and downstream use |
| Graphs/RootOffTarget.lean | 92–95, 97–101 | review | no explicit caller, check attributes and downstream use |
| Graphs/SchemeConstants.lean | 69–83, 85–134, 136–141, 143–146, 198–217 | review | no explicit caller, check attributes and downstream use |
| Graphs/SelfEnergy.lean | 302–314 | review | no explicit caller, check attributes and downstream use |
| Graphs/SolveLoops.lean | 40–96 | review | no explicit caller, check attributes and downstream use |
| Graphs/Splitting.lean | 50–67 | review | no explicit caller, check attributes and downstream use |
| Graphs/StruckLine.lean | 18–19 | review | no explicit caller, check attributes and downstream use |
| Graphs/TargetGluonD.lean | 22–35, 72–77, 79–89 | review | no explicit caller, check attributes and downstream use |
| Graphs/TreePdfCollins.lean | 901–904 | review | no explicit caller, check attributes and downstream use |
| Graphs/Uncross.lean | 465–470, 719–727, 750–769, 771–778, 780–805 | review | no explicit caller, check attributes and downstream use |
| Main.lean | 109–130, 196–231 | review | no explicit caller, check attributes and downstream use |
| Regions/Approximator.lean | 295–330, 365–375, 377–399, 456–467, 506–510, 512–521, 559–561 | review | no explicit caller, check attributes and downstream use |
| Regions/Examples.lean | 195–196, 198–202, 214–219, 221–263, 265–312, 314–359, 361–404, 406–441, 483–495, 599–602, 604–651, 653–680, 682–692 | review | no explicit caller, check attributes and downstream use |
| Regions/Hypotheses.lean | 1022–1045 | review | no explicit caller, check attributes and downstream use |
| Regions/RegionDec.lean | 165–218 | review | no explicit caller, check attributes and downstream use |
| Renorm/CouplingExpansion.lean | 34–47 | review | no explicit caller, check attributes and downstream use |
| Renorm/CouplingFactors.lean | 68–77 | review | no explicit caller, check attributes and downstream use |
| Renorm/CouplingFlavor.lean | 37–59 | review | no explicit caller, check attributes and downstream use |
| Renorm/CouplingMatching.lean | 28–43 | review | no explicit caller, check attributes and downstream use |
| Renorm/CouplingQQG.lean | 23–36, 38–52 | review | no explicit caller, check attributes and downstream use |
| Renorm/CouplingSeries.lean | 48–61 | review | no explicit caller, check attributes and downstream use |
| Renorm/Hypotheses.lean | 145–152, 154–162, 163–171, 199–202, 214–227 | review | no explicit caller, check attributes and downstream use |
| Renorm/Laurent.lean | 41–63 | review | no explicit caller, check attributes and downstream use |
| Renorm/MSbar.lean | 64–73, 87–108, 146–152 | review | no explicit caller, check attributes and downstream use |
| Renorm/Vacuity.lean | 57–65, 77–90, 178–185, 187–195 | review | no explicit caller, check attributes and downstream use |
| Subtraction/Identity.lean | 102–148, 150–175, 177–199 | review | no explicit caller, check attributes and downstream use |
| Subtraction/Linear.lean | 27–34 | review | no explicit caller, check attributes and downstream use |
| Subtraction/Remainder.lean | 31–37 | review | no explicit caller, check attributes and downstream use |
| Subtraction/RemainderAbstract.lean | 114–137 | review | no explicit caller, check attributes and downstream use |
| Ward/CurrentWard.lean | 82–120, 122–131 | review | no explicit caller, check attributes and downstream use |
| Ward/WardIdentity.lean | 23–54 | review | no explicit caller, check attributes and downstream use |
| Assembly/BornSubtraction.lean | 9–14, 31–45, 47–62 | review | no root path found, may be implicit or shared |
| Assembly/Coefficient.lean | 128–144 | review | no root path found, may be implicit or shared |
| Assembly/CoefficientInduction.lean | 7–15, 17–29, 48–55, 57–63, 65–74, 76–82, 113–122, 124–138, 156–167 | review | no root path found, may be implicit or shared |
| Assembly/CtClassify.lean | 190–220, 277–292 | review | no root path found, may be implicit or shared |
| Assembly/CtClassifyLegs.lean | 178–189, 379–764 | review | no root path found, may be implicit or shared |
| Assembly/CtKeep.lean | 22–24, 91–92 | review | no root path found, may be implicit or shared |
| Assembly/FactorizeRemainder.lean | 167–170, 172–191, 193–203 | review | no root path found, may be implicit or shared |
| Assembly/FermionOrderRelabel.lean | 15–64 | review | no root path found, may be implicit or shared |
| Assembly/FermionOrderWellFormed.lean | 9–29, 31–51, 53–56, 58–67, 69–83, 85–225, 227–251, 253–331, 333–344, 346–394 | review | no root path found, may be implicit or shared |
| Assembly/LinePolesIntegral.lean | 58–73 | review | no root path found, may be implicit or shared |
| Assembly/MatchingSplit.lean | 28–41, 43–55 | review | no root path found, may be implicit or shared |
| Assembly/OddOrder.lean | 19–30 | review | no root path found, may be implicit or shared |
| Assembly/OrderTwoLadderNest.lean | 19–21, 23–26, 28–34, 36–47, 49–58, 60–89 | review | no root path found, may be implicit or shared |
| Assembly/PartnerIdentity.lean | 107–122 | review | no root path found, may be implicit or shared |
| Assembly/PartnerIdentityAnti.lean | 253–272, 274–293 | review | no root path found, may be implicit or shared |
| Assembly/PartnerIdentityAntiChain.lean | 130–160, 162–189, 191–209, 227–280, 282–333 | review | no root path found, may be implicit or shared |
| Assembly/PartnerIdentityProjectedQ.lean | 133–157 | review | no root path found, may be implicit or shared |
| Assembly/PartnerIdentityProjectedR.lean | 152–176, 410–431, 473–494, 597–641, 643–655 | review | no root path found, may be implicit or shared |
| Assembly/PartnerIdentityRegions.lean | 401–417, 419–435, 437–453 | review | no root path found, may be implicit or shared |
| Assembly/PartnerIdentityRouting.lean | 223–254, 256–291 | review | no root path found, may be implicit or shared |
| Assembly/PartnerIdentityValues.lean | 20–49, 51–88, 90–125, 127–144, 146–157, 182–213, 215–229, 231–280, 282–290, 292–329 | review | no root path found, may be implicit or shared |
| Assembly/PartonicKernel.lean | 7–10, 12–33, 35–47, 49–61, 63–72 | review | no root path found, may be implicit or shared |
| Assembly/PartonicPDFReduction.lean | 8–27, 29–55, 57–64, 66–77 | review | no root path found, may be implicit or shared |
| Assembly/PartonicTwoLoop.lean | 8–17, 19–32 | review | no root path found, may be implicit or shared |
| Assembly/PdfChainGluon.lean | 22–27, 29–44, 90–101, 122–125, 127–143 | review | no root path found, may be implicit or shared |
| Assembly/PdfTwoEmission.lean | 52–78, 80–92, 94–106, 108–127, 129–172, 179–199, 201–244, 278–289, 291–304, 348–366, 367–383 | review | no root path found, may be implicit or shared |
| Assembly/RelabelRemainder.lean | 63–68 | review | no root path found, may be implicit or shared |
| Assembly/RemainderPieces.lean | 82–86 | review | no root path found, may be implicit or shared |
| Assembly/RouteChange.lean | 106–119, 121–147 | review | no root path found, may be implicit or shared |
| Assembly/RouteClassLimit.lean | 17–43, 45–62, 71–78, 80–88 | review | no root path found, may be implicit or shared |
| Assembly/RouteEval.lean | 19–63, 65–67, 69–71, 73–78, 80–92, 94–102, 104–116, 118–120, 122–135, 137–143, 145–155, 157–164, 166–172, 174–181, 183–201, 202–207, 208–213, 215–221, 222–226, 228–266, 267–273, 275–323, 325–350 | review | no root path found, may be implicit or shared |
| Assembly/RouteTransport.lean | 117–144, 146–167, 198–267 | review | no root path found, may be implicit or shared |
| Assembly/RouteTree.lean | 142–172 | review | no root path found, may be implicit or shared |
| Assembly/RouteUVValue.lean | 37–45, 55–63, 65–92, 94–109, 111–130, 132–145, 147–178, 180–197, 199–236 | review | no root path found, may be implicit or shared |
| Assembly/RouteVertex.lean | 85–115, 117–139, 141–168 | review | no root path found, may be implicit or shared |
| Assembly/TwoLoopLimit.lean | 7–19, 51–63 | review | no root path found, may be implicit or shared |
| DimReg/ComplexMass.lean | 40–49, 697–709, 717–758 | review | no root path found, may be implicit or shared |
| DimReg/Endpoint.lean | 64–79, 110–126 | review | no root path found, may be implicit or shared |
| DimReg/EndpointBeta.lean | 17–18, 74–79, 81–89, 91–92, 94–95, 97–108, 110–147, 149–150, 152–182, 184–194, 196–213, 215–238 | review | no root path found, may be implicit or shared |
| DimReg/FeynmanParam.lean | 15–16, 18–27, 29–34, 36–45, 47–60, 62–69 | review | no root path found, may be implicit or shared |
| DimReg/LimitCont.lean | 111–121 | review | no root path found, may be implicit or shared |
| DimReg/MasterIntegrals.lean | 84–107, 157–174, 203–214 | review | no root path found, may be implicit or shared |
| DimReg/Sphere.lean | 41–58, 60–76 | review | no root path found, may be implicit or shared |
| Foundations/Color.lean | 20–21, 30–32, 190–224, 226–261, 263–272, 274–279, 281–284, 286–292, 294–305, 307–343, 345–419 | review | no root path found, may be implicit or shared |
| Foundations/ColorQuartic.lean | 20–27, 29–43, 45–54, 56–80, 81–87, 89–139 | review | no root path found, may be implicit or shared |
| Foundations/ColorSU3.lean | 30–36, 38–46, 48–60, 78–81, 83–96, 98–103, 104–112, 113–121, 122–130, 131–141, 143–165, 237–238, 240–241, 243–248, 263–267 | review | no root path found, may be implicit or shared |
| Foundations/Contour.lean | 26–30, 32–69, 71–103, 105–159, 161–172, 174–180, 182–186, 188–193, 195–314 | review | no root path found, may be implicit or shared |
| Foundations/DiracModelD.lean | 148–153 | review | no root path found, may be implicit or shared |
| Graphs/BornCheck.lean | 128–144, 181–193 | review | no root path found, may be implicit or shared |
| Graphs/BridgeGgg.lean | 25–36, 38–42, 44–56, 58–62, 64–67, 69–123, 125–147, 149–176 | review | no root path found, may be implicit or shared |
| Graphs/BridgeGggDirac.lean | 147–167, 169–191, 193–196, 198–203, 205–227, 229–267, 269–301, 303–309, 311–324 | review | no root path found, may be implicit or shared |
| Graphs/BridgeGggExample.lean | 16–29, 31–44, 46–50, 52–59, 61–133 | review | no root path found, may be implicit or shared |
| Graphs/BridgeGggFour.lean | 33–53, 54–123, 246–275, 277–283, 292–374, 376–394, 396–414 | review | no root path found, may be implicit or shared |
| Graphs/BridgeGggLorentz.lean | 67–83, 132–171, 173–189, 191–233 | review | no root path found, may be implicit or shared |
| Graphs/BridgeGggOne.lean | 23–84, 86–136, 138–189 | review | no root path found, may be implicit or shared |
| Graphs/BridgeGggShape.lean | 17–66, 68–105, 107–120, 122–136, 138–145, 147–150, 152–155, 157–159, 161–172, 173–547 | review | no root path found, may be implicit or shared |
| Graphs/CDR.lean | 91–93, 103–111, 113–135, 137–145, 199–215, 217–220, 222–227, 229–234, 250–255, 257–262, 350–351, 358–361, 363–367, 369–379, 387–392, 405–412, 456–481 | review | no root path found, may be implicit or shared |
| Graphs/CDREps.lean | 72–78, 80–97, 140–176 | review | no root path found, may be implicit or shared |
| Graphs/CDREpsMoments.lean | 23–39, 41–47 | review | no root path found, may be implicit or shared |
| Graphs/CutGraph.lean | 238–242 | review | no root path found, may be implicit or shared |
| Graphs/FermionChain.lean | 90–92, 100–103, 187–189, 191–192, 194–208, 247–253, 271–274 | review | no root path found, may be implicit or shared |
| Graphs/FermionOrder.lean | 68–71, 201–206, 208–226, 228–268, 270–287, 289–400, 402–416, 418–482, 484–501, 503–510, 512–573, 575–613, 615–629, 631–634, 636–643, 645–648, 650–653 | review | no root path found, may be implicit or shared |
| Graphs/FeynmanHelpers.lean | 78–85 | review | no root path found, may be implicit or shared |
| Graphs/GraphExpr.lean | 1544–1552, 1837–1839, 1841–1843, 1845–1847, 1849–1851, 1861–1863, 1865–1867, 2210–2216, 2609–2612, 2614–2616, 2774–2776, 2786–2791, 2793–2799, 2826–2842, 3173–3191, 3810–3820, 3822–3826, 3828–3861, 4041–4052, 4310–4312, 4920–4926, 4935–4938, 5096–5101, 5103–5110, 5112–5129, 5219–5240, 5242–5263, 5383–5396, 5548–5552, 5554–5562, 5564–5569 | review | no root path found, may be implicit or shared |
| Graphs/GraphExprExamples.lean | 46–60, 62–100 | review | no root path found, may be implicit or shared |
| Graphs/HardLoopValue.lean | 60–71 | review | no root path found, may be implicit or shared |
| Graphs/LightFront.lean | 76–83 | review | no root path found, may be implicit or shared |
| Graphs/MultiChainDExamples.lean | 44–59 | review | no root path found, may be implicit or shared |
| Graphs/OfMatrix.lean | 31–33, 39–41, 117–119 | review | no root path found, may be implicit or shared |
| Graphs/OneGluonBlob.lean | 21–28, 30–60, 62–92, 94–123, 125–134, 136–181, 183–202 | review | no root path found, may be implicit or shared |
| Graphs/OpenTasks.lean | 27–34, 36–44, 46–53, 97–109, 122–135, 137–147 | review | no root path found, may be implicit or shared |
| Graphs/PairChainNestExamples.lean | 122–131, 133–139 | review | no root path found, may be implicit or shared |
| Graphs/PairFlow.lean | 31–37 | review | no root path found, may be implicit or shared |
| Graphs/PairFlowExamples.lean | 23–36, 38–46, 48–54 | review | no root path found, may be implicit or shared |
| Graphs/PartonicAgreement.lean | 26–45, 95–115 | review | no root path found, may be implicit or shared |
| Graphs/PartonicEval.lean | 106–124, 126–138, 280–288, 290–302 | review | no root path found, may be implicit or shared |
| Graphs/PartonicExpansion.lean | 8–15, 17–95, 97–105, 107–129, 131–209, 211–219, 221–224, 226–232, 234–293, 295–313, 315–324, 326–446 | review | no root path found, may be implicit or shared |
| Graphs/PartonicReal.lean | 128–133, 135–181, 183–186, 188–211 | review | no root path found, may be implicit or shared |
| Graphs/PartonicRealZ.lean | 329–373, 383–400, 402–408, 410–421, 423–428, 430–434, 436–443, 445–448, 450–455, 457–460, 462–470, 472–516, 518–562, 564–596, 598–601, 603–621, 632–635, 687–742 | review | no root path found, may be implicit or shared |
| Graphs/PartonicValues.lean | 77–85 | review | no root path found, may be implicit or shared |
| Graphs/QuarkReturns.lean | 144–157 | review | no root path found, may be implicit or shared |
| Graphs/RelabelValue.lean | 491–520, 522–540, 542–550 | review | no root path found, may be implicit or shared |
| Graphs/RootOffTarget.lean | 37–62, 79–82, 84–90 | review | no root path found, may be implicit or shared |
| Graphs/SchemeConstants.lean | 42–45, 47–58, 60–67, 149–195 | review | no root path found, may be implicit or shared |
| Graphs/SolveLoops.lean | 17–22, 24–26, 28–38 | review | no root path found, may be implicit or shared |
| Graphs/StruckLine.lean | 71–115 | review | no root path found, may be implicit or shared |
| Graphs/TargetGluonD.lean | 37–51, 53–60, 62–70 | review | no root path found, may be implicit or shared |
| Graphs/TreePdfCollins.lean | 274–277, 910–912, 948–952 | review | no root path found, may be implicit or shared |
| Graphs/Uncross.lean | 57–60, 351–354, 729–748 | review | no root path found, may be implicit or shared |
| Regions/Approximator.lean | 164–171, 350–352, 354–363, 416–453, 523–538, 628–634 | review | no root path found, may be implicit or shared |
| Regions/Examples.lean | 135–150, 152–189, 191–193, 204–206, 208–212, 497–511, 513–546, 548–561, 563–578, 580–597 | review | no root path found, may be implicit or shared |
| Regions/Region.lean | 135–137, 142–147 | review | no root path found, may be implicit or shared |
| Regions/RegionDec.lean | 34–38, 40–79, 81–131, 133–143, 145–155, 157–163, 219–222, 224–239, 240–258 | review | no root path found, may be implicit or shared |
| Renorm/CouplingComposition.lean | 7–30 | review | no root path found, may be implicit or shared |
| Renorm/CouplingExpansion.lean | 15–23, 25–32 | review | no root path found, may be implicit or shared |
| Renorm/CouplingFactors.lean | 12–15, 17–22, 32–39, 41–47, 49–55, 57–66 | review | no root path found, may be implicit or shared |
| Renorm/CouplingFlavor.lean | 14–16, 18–28, 30–35 | review | no root path found, may be implicit or shared |
| Renorm/CouplingGhost.lean | 19–24, 26–30, 32–50, 52–60 | review | no root path found, may be implicit or shared |
| Renorm/CouplingMatching.lean | 45–53, 55–63 | review | no root path found, may be implicit or shared |
| Renorm/CouplingPower.lean | 16–23, 25–32, 34–38, 40–42, 44–53, 55–72 | review | no root path found, may be implicit or shared |
| Renorm/CouplingQQG.lean | 9–21 | review | no root path found, may be implicit or shared |
| Renorm/CouplingSeries.lean | 12–18, 20–24, 26–34, 36–46 | review | no root path found, may be implicit or shared |
| Renorm/CouplingSubstitution.lean | 7–18, 20–46, 48–79, 81–100, 102–111, 113–136 | review | no root path found, may be implicit or shared |
| Renorm/Hypotheses.lean | 96–100, 120–136, 138–143, 173–177, 179–182, 184–187, 189–192 | review | no root path found, may be implicit or shared |
| Renorm/MSbar.lean | 38–62, 122–123 | review | no root path found, may be implicit or shared |
| Renorm/Vacuity.lean | 22–25, 27–46, 48–55, 67–75, 92–96, 98–105, 107–121, 123–128, 130–134, 136–176 | review | no root path found, may be implicit or shared |
| Subtraction/Identity.lean | 62–66, 67–73, 74–96, 98–100 | review | no root path found, may be implicit or shared |
| Subtraction/RemainderAbstract.lean | 65–69, 71–74, 76–85, 87–112 | review | no root path found, may be implicit or shared |
| Ward/CurrentWard.lean | 62–80 | review | no root path found, may be implicit or shared |
| Ward/Eikonal.lean | 17–19, 21–27, 29–35 | review | no root path found, may be implicit or shared |
| Graphs/GluonPDF.lean | 47–54, 96–117, 119–129, 131–158, 160–162, 164–175, 177–185, 187–202 | work | gluon channel #288 |
| Graphs/GluonPDFBase.lean | 10–26, 28–43 | work | gluon channel #288 |
| Graphs/GluonPDFCanonical.lean | 9–36 | work | gluon channel #288 |
| Graphs/GluonPDFClassify.lean | 43–154 | work | gluon channel #288 |
| Graphs/GluonPDFColor.lean | 20–25, 27–38, 53–60, 62–67 | work | gluon channel #288 |
| Graphs/GluonPDFContraction.lean | 9–20, 22–35, 37–40, 42–57, 59–72, 74–84, 86–93 | work | gluon channel #288 |
| Graphs/GluonPDFCubic.lean | 98–110, 112–169 | work | gluon channel #288 |
| Graphs/GluonPDFCubicSum.lean | 10–16, 18–46, 48–56, 58–73, 75–87, 89–99 | work | gluon channel #288 |
| Graphs/GluonPDFCut.lean | 8–24, 32–39, 49–53, 61–67, 69–83 | work | gluon channel #288 |
| Graphs/GluonPDFCutTerms.lean | 10–16, 30–37, 39–49 | work | gluon channel #288 |
| Graphs/GluonPDFDensity.lean | 8–10, 12–25, 27–36, 45–51, 59–65, 67–83 | work | gluon channel #288 |
| Graphs/GluonPDFDirection.lean | 38–45, 46–76, 92–105 | work | gluon channel #288 |
| Graphs/GluonPDFEvaluator.lean | 21–29, 36–68, 70–72, 74–89 | work | gluon channel #288 |
| Graphs/GluonPDFExample.lean | 5–16, 18–21, 23–67, 69–87 | work | gluon channel #288 |
| Graphs/GluonPDFExternal.lean | 9–15, 17–31, 33–39, 41–58, 60–78, 80–105 | work | gluon channel #288 |
| Graphs/GluonPDFIncidence.lean | 7–57, 59–66 | work | gluon channel #288 |
| Graphs/GluonPDFIntegration.lean | 11–16, 18–29, 31–40, 42–67, 69–83 | work | gluon channel #288 |
| Graphs/GluonPDFLines.lean | 20–32, 42–57 | work | gluon channel #288 |
| Graphs/GluonPDFMixed.lean | 20–25, 27–30, 32–83, 85–95, 97–100, 102–111, 113–132, 134–145 | work | gluon channel #288 |
| Graphs/GluonPDFNumerator.lean | 47–51, 53–65, 83–86, 88–99 | work | gluon channel #288 |
| Graphs/GluonPDFPhase.lean | 9–19, 21–41 | work | gluon channel #288 |
| Graphs/GluonPDFProfile.lean | 15–27, 70–87 | work | gluon channel #288 |
| Graphs/GluonPDFProjected.lean | 71–84, 86–107, 109–123, 125–135, 137–169 | work | gluon channel #288 |
| Graphs/GluonPDFRealSum.lean | 9–12, 14–17, 31–34, 36–44, 46–66, 68–75, 77–114 | work | gluon channel #288 |
| Graphs/GluonPDFReflection.lean | 8–15, 17–19, 21–26, 28–54, 56–65, 67–71, 73–92, 101–109, 111–117, 119–125, 127–136, 138–154 | work | gluon channel #288 |
| Graphs/GluonPDFRouted.lean | 153–165, 167–170, 172–222, 224–234, 236–255 | work | gluon channel #288 |
| Graphs/GluonPDFRouting.lean | 7–18, 20–31, 33–42 | work | gluon channel #288 |
| Graphs/GluonPDFSelected.lean | 9–63 | work | gluon channel #288 |
| Graphs/GluonPDFSpin.lean | 10–22, 24–37, 39–48, 50–64, 115–131 | work | gluon channel #288 |
| Graphs/GluonPDFSum.lean | 35–41, 43–48, 49–81, 98–104, 125–131, 132–164 | work | gluon channel #288 |
| Graphs/GluonPDFTadpoleComponents.lean | 9–28, 30–60, 62–72, 74–105, 107–123 | work | gluon channel #288 |
| Graphs/GluonPDFTadpoleIntegral.lean | 9–19, 21–30, 32–65, 67–91 | work | gluon channel #288 |
| Graphs/GluonPDFTadpoleRouting.lean | 9–22, 24–51, 53–77, 79–90, 92–103, 105–113, 115–137, 139–159, 161–183, 185–238, 240–261, 263–284 | work | gluon channel #288 |
| Graphs/GluonPDFTadpoleSum.lean | 11–15, 28–48, 60–89, 91–107, 109–135, 137–155, 157–176 | work | gluon channel #288 |
| Graphs/GluonPDFThird.lean | 42–75, 77–94, 96–162, 164–179 | work | gluon channel #288 |
| Graphs/GluonPDFThreeReal.lean | 33–45, 80–98 | work | gluon channel #288 |
| Graphs/GluonPDFTopology.lean | 36–60, 85–90, 129–175 | work | gluon channel #288 |
| Graphs/GluonPDFTrace.lean | 14–21, 29–41, 55–70, 72–83, 85–98 | work | gluon channel #288 |
| Graphs/GluonPDFVertices.lean | 8–16, 18–30, 32–38, 47–58, 60–72 | work | gluon channel #288 |
| Graphs/GluonPDFVirtual.lean | 9–19, 21–27, 29–39, 41–54, 78–96, 113–122, 124–147, 149–163, 165–179 | work | gluon channel #288 |
| Graphs/GluonPDFVirtualProfile.lean | 26–42 | work | gluon channel #288 |
| Graphs/GluonPDFVirtualRouting.lean | 94–99 | work | gluon channel #288 |
| Graphs/GluonPDFVirtualSum.lean | 11–16, 18–35, 37–47, 49–71, 73–90 | work | gluon channel #288 |
| Graphs/GluonPDFWeights.lean | 58–70, 72–87, 89–113, 115–144 | work | gluon channel #288 |
| Graphs/GluonPDFWire.lean | 84–109, 111–123, 125–142, 144–167 | work | gluon channel #288 |
| Graphs/TwoLoopVertices.lean | 11–13, 15–21, 23–25, 27–36, 38–45, 47–57, 59–62, 64–69, 71–79, 81–85, 87–93, 95–128, 130–159, 161–169, 171–178, 180–231, 233–267, 269–279, 281–292, 294–297, 299–305, 307–310, 312–323, 325–364, 366–377, 379–383, 385–398, 400–412, 414–431 | work | higher-order vertex rules #292 |
| Assembly/AssemblyBorn.lean | 26–39, 140–146, 148–166 | work | matching, witness or Wilson work |
| Assembly/CoeffKernelAnti.lean | 15–29, 31–49, 51–62 | work | matching, witness or Wilson work |
| Assembly/DimRegRegionSplit.lean | 35–49, 51–86, 88–95, 97–117 | work | matching, witness or Wilson work |
| Assembly/DimRegTermLimit.lean | 155–161, 192–216, 265–290 | work | matching, witness or Wilson work |
| Assembly/DimRegTreeLimit.lean | 145–187 | work | matching, witness or Wilson work |
| Assembly/DimRegTreePole.lean | 150–183 | work | matching, witness or Wilson work |
| Assembly/DimRegTreeSplit.lean | 25–32, 34–47, 49–87 | work | matching, witness or Wilson work |
| Assembly/HardKernelAntiKernel.lean | 15–31 | work | matching, witness or Wilson work |
| Assembly/HardKernelAntiLines.lean | 26–28 | work | matching, witness or Wilson work |
| Assembly/HardKernelAntiOpen.lean | 53–58 | work | matching, witness or Wilson work |
| Assembly/HardKernelAntiValue.lean | 177–188 | work | matching, witness or Wilson work |
| Assembly/HardKernelAntiWord.lean | 114–119 | work | matching, witness or Wilson work |
| Assembly/HardKernelCoeff.lean | 31–75, 77–84 | work | matching, witness or Wilson work |
| Assembly/HardKernelCoeffOne.lean | 384–388, 390–409, 411–430, 432–443 | work | matching, witness or Wilson work |
| Assembly/HardKernelCt.lean | 287–299, 341–350, 380–390, 666–673, 675–683, 685–691, 763–770, 772–780, 782–788, 939–946, 948–956, 958–964, 1130–1137, 1139–1151, 1153–1161 | work | matching, witness or Wilson work |
| Assembly/HardKernelCtRelabel.lean | 325–334, 367–382, 462–468, 491–499 | work | matching, witness or Wilson work |
| Assembly/HardKernelDelta.lean | 183–190, 263–272, 331–367, 369–393, 412–436, 438–481, 483–512, 514–536 | work | matching, witness or Wilson work |
| Assembly/HardKernelF1.lean | 28–54, 56–67, 69–97, 99–103, 112–116, 118–129, 131–141, 143–150, 152–162, 164–171, 173–184, 186–194, 196–212, 214–236, 238–260 | work | matching, witness or Wilson work |
| Assembly/HardKernelF1Value.lean | 132–191 | work | matching, witness or Wilson work |
| Assembly/HardKernelLimit.lean | 56–155, 157–190, 192–198, 200–204, 206–257 | work | matching, witness or Wilson work |
| Assembly/HardKernelOneCut.lean | 284–289, 350–358, 461–470 | work | matching, witness or Wilson work |
| Assembly/HardKernelQuark.lean | 23–27, 29–31, 33–40, 42–46, 48–52, 54–63, 65–90, 92–101, 103–115, 117–122, 124–170, 172–187, 208–212, 222–228, 230–233, 235–279, 281–329, 331–346, 348–361, 363–436, 471–488, 490–522, 524–542, 544–571 | work | matching, witness or Wilson work |
| Assembly/HardKernelReal.lean | 196–200 | work | matching, witness or Wilson work |
| Assembly/HardKernelRealNestedClass.lean | 307–315, 359–367 | work | matching, witness or Wilson work |
| Assembly/HardKernelRealNestedTerms.lean | 85–94, 96–119 | work | matching, witness or Wilson work |
| Assembly/HardKernelRealNum.lean | 428–444 | work | matching, witness or Wilson work |
| Assembly/HardKernelRealPair.lean | 100–111, 130–143, 234–240, 242–280, 282–304 | work | matching, witness or Wilson work |
| Assembly/HardKernelRealPdfMatch.lean | 341–375 | work | matching, witness or Wilson work |
| Assembly/HardKernelRealPdfRoute.lean | 29–30 | work | matching, witness or Wilson work |
| Assembly/HardKernelRealTopPre.lean | 300–334, 336–372 | work | matching, witness or Wilson work |
| Assembly/HardKernelRealValue.lean | 221–239, 272–288, 414–442 | work | matching, witness or Wilson work |
| Assembly/HardKernelRegionCt.lean | 73–94, 96–111, 113–120, 185–197, 237–250, 310–328 | work | matching, witness or Wilson work |
| Assembly/HardKernelRegionLim.lean | 364–391 | work | matching, witness or Wilson work |
| Assembly/HardKernelRegionLimReal.lean | 131–139, 181–188, 240–269 | work | matching, witness or Wilson work |
| Assembly/HardKernelRegionRealJump.lean | 19–22, 24–85, 87–101, 103–111, 113–142, 144–158 | work | matching, witness or Wilson work |
| Assembly/HardKernelRegionRealRadial.lean | 24–31, 33–66, 68–84, 101–114, 216–231, 233–265, 300–329, 331–400 | work | matching, witness or Wilson work |
| Assembly/HardKernelRegionRealRungClass.lean | 122–129, 131–138, 140–151 | work | matching, witness or Wilson work |
| Assembly/HardKernelRegionRealTerms.lean | 226–233, 245–253, 306–313, 315–322, 324–332, 334–342, 395–402, 404–411, 413–421, 423–435 | work | matching, witness or Wilson work |
| Assembly/HardKernelRegionRealWord.lean | 96–101 | work | matching, witness or Wilson work |
| Assembly/HardKernelRelabel.lean | 262–267 | work | matching, witness or Wilson work |
| Assembly/HardKernelRelabelValue.lean | 371–394, 507–519, 520–533, 656–668, 669–682, 804–816, 817–830, 945–957, 958–973 | work | matching, witness or Wilson work |
| Assembly/HardKernelTreeWeight.lean | 19–180, 182–208 | work | matching, witness or Wilson work |
| Assembly/HardKernelTwoCut.lean | 82–89, 744–824, 826–835, 837–848 | work | matching, witness or Wilson work |
| Assembly/HardKernelVertexAgree.lean | 280–287, 298–303, 305–313, 315–325, 327–344 | work | matching, witness or Wilson work |
| Assembly/HardKernelVertexLoop.lean | 121–125, 127–131, 163–395 | work | matching, witness or Wilson work |
| Assembly/HardKernelVertexRegionKin.lean | 29–35 | work | matching, witness or Wilson work |
| Assembly/HardKernelVertexRegionLimit.lean | 264–284 | work | matching, witness or Wilson work |
| Assembly/HardKernelVertexRelabel.lean | 549–561 | work | matching, witness or Wilson work |
| Assembly/HardKernelVertexRight.lean | 98–101, 103–127 | work | matching, witness or Wilson work |
| Assembly/HolderPairing.lean | 17–40, 53–91, 93–132, 203–214, 216–220, 222–236, 238–247, 249–260, 262–266, 268–285, 287–317, 319–333 | work | matching, witness or Wilson work |
| Assembly/LowOrderChain.lean | 424–433, 783–800, 816–906, 1091–1119 | work | matching, witness or Wilson work |
| Assembly/LowOrderChainD4.lean | 45–51 | work | matching, witness or Wilson work |
| Assembly/OrderOneRelabelWilson.lean | 380–386 | work | matching, witness or Wilson work |
| Assembly/OrderOneTargetOnlyScope.lean | 15–27, 29–40, 42–45, 47–53, 55–88, 90–93, 95–101, 103–121 | work | matching, witness or Wilson work |
| Assembly/OrderOneWard.lean | 105–112, 228–236, 238–249, 251–267 | work | matching, witness or Wilson work |
| Assembly/OrderOneWardStep.lean | 91–114 | work | matching, witness or Wilson work |
| Assembly/OrderTwoAntiLadderSum.lean | 337–345 | work | matching, witness or Wilson work |
| Assembly/OrderTwoAntiRealSum.lean | 268–275, 392–399 | work | matching, witness or Wilson work |
| Assembly/OrderTwoLadder.lean | 48–53 | work | matching, witness or Wilson work |
| Assembly/OrderTwoLadderChain.lean | 48–49, 98–105, 107–110, 112–121 | work | matching, witness or Wilson work |
| Assembly/OrderTwoLadderNestClass.lean | 176–184 | work | matching, witness or Wilson work |
| Assembly/OrderTwoLadderPdfPre.lean | 296–297 | work | matching, witness or Wilson work |
| Assembly/OrderTwoLadderTerm.lean | 313–332, 334–343 | work | matching, witness or Wilson work |
| Assembly/OrderTwoRegionList.lean | 155–167 | work | matching, witness or Wilson work |
| Assembly/OrderTwoSkeleton.lean | 653–668, 669–675 | work | matching, witness or Wilson work |
| Assembly/PdfChainGluonMem.lean | 173–176, 178–181 | work | matching, witness or Wilson work |
| Assembly/PdfChainGluonPre.lean | 39–46 | work | matching, witness or Wilson work |
| Assembly/PdfTwoGraphs.lean | 71–86, 506–508, 510–561, 568–616 | work | matching, witness or Wilson work |
| Assembly/PdfTwoSum.lean | 155–164, 166–183, 185–203 | work | matching, witness or Wilson work |
| Assembly/PdfTwoVanish.lean | 69–84 | work | matching, witness or Wilson work |
| Assembly/RegionSumStruck.lean | 17–30, 32–60, 62–71, 73–83, 85–100, 102–110, 112–122 | work | matching, witness or Wilson work |
| Assembly/WilsonOneLimit.lean | 14–23, 25–38, 40–46 | work | matching, witness or Wilson work |
| Assembly/WilsonOnePdfPre.lean | 22–23, 25–26, 28–33, 35–45, 47–57, 59–68, 70–76, 78–81, 83–92, 93–130, 131–166, 168–173, 175–180, 182–199, 200–224, 225–251 | work | matching, witness or Wilson work |
| Assembly/WilsonOneVertexKernel.lean | 254–273 | work | matching, witness or Wilson work |
| Assembly/WilsonOneVertexPdf.lean | 16–41, 43–47, 49–79, 81–96, 98–113 | work | matching, witness or Wilson work |
| Assembly/WilsonOneVertexSum.lean | 52–57 | work | matching, witness or Wilson work |
| Assembly/WilsonPole.lean | 158–168, 170–201, 325–331, 338–373 | work | matching, witness or Wilson work |
| DimReg/SplitMixtureSum.lean | 273–281 | work | matching, witness or Wilson work |
| DimReg/WilsonAxioms.lean | 138–145, 160–163, 236–260, 262–271, 273–299, 301–341 | work | matching, witness or Wilson work |
| DimReg/WilsonProof.lean | 30–32 | work | matching, witness or Wilson work |
| DimReg/WilsonScaling.lean | 161–172 | work | matching, witness or Wilson work |
| Graphs/BridgeColor.lean | 208–216, 218–223 | work | matching, witness or Wilson work |
| Graphs/BridgeCutSign.lean | 26–36, 38–57 | work | matching, witness or Wilson work |
| Graphs/BridgeLine.lean | 133–138, 220–228, 238–268 | work | matching, witness or Wilson work |
| Graphs/BridgeSpin.lean | 157–163, 508–525, 526–593, 604–628 | work | matching, witness or Wilson work |
| Graphs/KGluonHardEnd.lean | 26–32, 34–39, 41–44, 46–53, 55–69 | work | matching, witness or Wilson work |
| Graphs/WilsonLine.lean | 23–25, 27–31 | work | matching, witness or Wilson work |
