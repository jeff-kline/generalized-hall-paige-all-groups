-- SPDX-License-Identifier: GPL-3.0-only
module

public import Mathlib

/-! # Data for `M11` (generated, do not edit)

Written by `lean/scripts/gen_m11.py` from the certificates `verification/first14/M11-9-2.cert` and
`M11-9-6.cert` of the paper, with the element numbering of `small.cpp` / `verify.cpp`.  A permutation `p`
of `0, ..., 10` is the number `sum p(i) 16^i`.  Nothing here is trusted: `HPA/M11.lean` checks it. -/

@[expose] public section

namespace HPA.M11Data

def genX : Nat := 3399539401360
def genY : Nat := 11617995925315

def vs : List Nat := [11649936536080, 7315831067200, 10331719025200,
  9157794751120, 8259579056800, 5984101180000,
  4511386595920, 3601626256000, 1347082879600]

def ds : List Nat := [11649936536080, 3399539401360, 11631679008850, 3395785556050, 8054273122450, 9184377843730,
  8068776804880, 9157794751120, 4511386595920, 7229673013840, 4503061029010, 7247930540050,
  3893271806050, 11491211567170, 4843198034050, 6907206148210, 3870997246480, 8015370617440,
  11499259265680, 9224001778240, 4849916158480, 7783997584000, 11232506634880, 6879018758800,
  9441734926960, 4021785543280, 11079262749280, 4954686448240, 7165911081520, 7978059706450,
  3960370192960, 7117085491840, 4907152519840, 9248964845650, 7804937326690, 10120693486240,
  11207273037970, 3676935123010, 9421605720130, 1813673185840, 4025549873170, 11371248975970,
  11086508298370, 5925252001810, 4962473054290, 8321038438960, 7171004985490, 5042686238770,
  8402589286450, 9095030988850, 3940234694770, 5815762387090, 7122188832850, 8904649167520,
  4901524897810, 6685526929570, 9029251330210, 8130701836450, 9102817595920, 10463939633170,
  10265801932930, 5729931260560, 7926732857920, 10390946210320, 4649594146930, 10132241277010,
  8359418880130, 6843344257090, 3682838516320, 10412679712930, 8144392884880, 1607832449170,
  1463132840050, 6204406792720, 9505108079200, 1693663576720, 7297573539970, 1823603048530,
  8879151333490, 5091022303330, 11345213231680, 1680516730930, 10186175025250, 9992060699200,
  5954772112000, 11310126756400, 6688214389360, 4639931667040, 6020074127410, 6946919321650,
  5040801976960, 6212721873010, 8424598561360, 1544448258640, 1555723423810, 1737408868960,
  5787579191920, 3716616061600, 7315831067200, 6052536475810, 4782550356130, 5722953093250,
  9008587358800, 10205234700880, 3730307109010, 6848447599120, 10478161252960, 10283251020400,
  11583867990130, 7939889139730, 1397802754720, 11571522245200, 10331719025200, 6977513157280,
  3786388316290, 9322585395760, 11297781010450, 5100145824400, 1615890633280, 1457763164800,
  9514231599250, 3799544599120, 4772088873520, 8259579056800, 6146927116960, 6151494643810,
  6087707275840, 10009509785650, 5603477381680, 11425036128880, 5984101180000, 11443293655090,
  9294665388130, 1347082879600, 5598107705410, 1732841341090, 3601626256000, 3604845334690,
  8274617503810, 10588004905600, 1414716027010, 10313461497970, 1329367457890, 10606262431810]

def reps : List Nat := [11617995925315, 3405983852650, 2474262308755, 2613847537690, 2513445613930, 2618403817795,
  8124333629770, 9114306816355, 8128899848530, 2510230731265, 590308717930, 9097674002770,
  2643640558345, 487632315715, 8131048610305, 1668337448530, 3743401706890, 9093107028745,
  10404561527890, 11304725710195, 1469426406535, 8109306454585, 3316141959250, 3747970439440,
  567764679205, 10256922580600, 9073509937825, 11023327442770, 11300973466000, 509645783845,
  10455621833815, 9921695622535, 3677187892225, 1688732988070, 3715222706725, 5807645750800,
  1590382597720, 1119277692280, 11369340683785, 10383625978420, 11308757422885, 5942660924560,
  11550847112455, 11229528924295, 6607982900305, 11339352736915, 3327145546360, 5592091957315,
  3720852578425, 7869876839440, 3819403089160, 4003288391800, 4408574322265, 3642746238490,
  11013123904135, 6133250529130, 11280036868225, 8964966463120, 4628271212545, 6618983385235,
  3686844080500, 8419817105665, 9423277171795, 5813004939430, 7306066798345, 4421990246170,
  11352689551750, 9033501450505, 7774034736730, 5916360941620, 4432849954105, 2239128815665,
  11223362344720, 6636702957940, 2227027868065, 9436968075370, 1582773380755, 11504477864515,
  7862627094580, 6629609325985, 2204736120745, 4007849629840, 4405081569670, 2218176971065,
  10447343658010, 3865862275690, 6809712215305, 2212287186340, 2851952924275, 9284011557925,
  5125817197825, 2297894966410, 9488515343620, 7739938518370, 311946732370, 2290300303210]

/-- Words in the two generators (`false` is the first). -/
def dWords : List (List Bool) := [[],
  [false],
  [true, true],
  [false, true, true],
  [true, true, false],
  [false, true, true, false],
  [true, true, false, true, true],
  [false, true, true, false, true, true],
  [true, true, false, true, true, false],
  [false, true, true, false, true, true, false],
  [true, true, false, true, true, false, true, true],
  [false, true, true, false, true, true, false, true, true],
  [true, false, true, false, true, false, true, true, true, false, true, true, false, true],
  [false, true, false, true, false, true, false, true, true, true, false, true, true, false, true],
  [true, false, true, false, true, false, true, true, true, false, true, true, false, true, false],
  [false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, false],
  [true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true],
  [true, true, true, false, true, false, true, false, true, true, true, false, true, true, false, true],
  [false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true],
  [false, true, true, true, false, true, false, true, false, true, true, true, false, true, true, false, true],
  [true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true],
  [true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false],
  [true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true],
  [false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true],
  [false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false],
  [false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true],
  [true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false],
  [true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true],
  [true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, false],
  [true, true, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true],
  [false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false],
  [false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true],
  [false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, false],
  [false, true, true, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true],
  [true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true],
  [true, false, true, true, true, false, true, true, false, true, false, true, false, true, false, true, true, false, true],
  [true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true],
  [true, true, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false],
  [false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true],
  [false, true, false, true, true, true, false, true, true, false, true, false, true, false, true, false, true, true, false, true],
  [false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true],
  [false, true, true, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false],
  [true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, true],
  [true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, false],
  [true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, true],
  [true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, true],
  [true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true],
  [true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false],
  [true, true, false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true],
  [true, true, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true],
  [false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, true],
  [false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, false],
  [false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, true],
  [false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, true],
  [false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true],
  [false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false],
  [false, true, true, false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true],
  [false, true, true, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true],
  [true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, true, false, true],
  [true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, true, false],
  [true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, true, false],
  [true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, true, false],
  [true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true],
  [true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, false, true, true, true, false, true],
  [true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, true, false, true],
  [true, false, true, true, true, false, true, true, false, true, false, true, false, true, false, true, true, false, true, true, true],
  [true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false],
  [true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true],
  [true, true, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true],
  [true, true, true, false, true, true, true, false, true, true, false, true, false, true, false, true, false, true, true, false, true],
  [false, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, true, false, true],
  [false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, true, false],
  [false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, true, false],
  [false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, true, false],
  [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true],
  [false, true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, false, true, true, true, false, true],
  [false, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, true, false, true],
  [false, true, false, true, true, true, false, true, true, false, true, false, true, false, true, false, true, true, false, true, true, true],
  [false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false],
  [false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true],
  [false, true, true, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true],
  [false, true, true, true, false, true, true, true, false, true, true, false, true, false, true, false, true, false, true, true, false, true],
  [true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true],
  [true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, true, false, true, false],
  [true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true],
  [true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false],
  [true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, false, true, true, true, false, true, false],
  [true, false, true, true, true, false, true, false, true, false, true, false, true, true, false, true, true, true, false, true, false, true],
  [true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, true, false, true, false],
  [true, false, true, true, true, false, true, true, false, true, false, true, false, true, false, true, true, false, true, true, true, false],
  [true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true],
  [true, true, false, true, false, true, true, true, false, true, true, false, true, false, true, false, true, false, true, true, false, true],
  [true, true, false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true],
  [true, true, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, false],
  [false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true],
  [false, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, true, false, true, false],
  [false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true],
  [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false],
  [false, true, false, true, true, true, false, true, false, true, false, true, false, true, true, false, true, true, true, false, true, false, true],
  [false, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, true, false, true, false],
  [false, true, false, true, true, true, false, true, true, false, true, false, true, false, true, false, true, true, false, true, true, true, false],
  [false, true, true, false, true, false, true, true, true, false, true, true, false, true, false, true, false, true, false, true, true, false, true],
  [false, true, true, false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true],
  [false, true, true, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, false],
  [true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true],
  [true, false, true, false, true, false, true, true, false, true, true, true, false, true, true, true, false, true, true, false, true, false, true],
  [true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true],
  [true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, true, false, true, true],
  [true, false, true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true],
  [true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, true],
  [true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true],
  [true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true],
  [true, false, true, true, true, false, true, false, true, false, true, false, true, true, false, true, true, true, false, true, false, true, false],
  [true, true, false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false],
  [true, true, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true],
  [true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, true, false, true],
  [false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true],
  [false, true, false, true, false, true, false, true, true, false, true, true, true, false, true, true, true, false, true, true, false, true, false, true],
  [false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true],
  [false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, true, false, true, true],
  [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, true],
  [false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true],
  [false, true, true, false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false],
  [false, true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, true, false, true],
  [true, false, true, false, true, false, true, false, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true],
  [true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false],
  [true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true],
  [true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, true, false, true, false, true, true],
  [true, false, true, false, true, false, true, true, false, true, true, true, false, true, true, true, false, true, true, false, true, false, true, false],
  [true, false, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, true, false, true, true, true, false, true],
  [true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true],
  [true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, false, true],
  [true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, true, false, true, true, true, false, true, false, true],
  [true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, true, false, true, false],
  [false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false],
  [false, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, true, false, true, false, true, true],
  [false, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, true, false, true, true, true, false, true],
  [false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, false, true],
  [false, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, true, false, true, true, true, false, true, false, true],
  [false, true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, true, false, true, false],
  [true, false, true, true, false, true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, true, true],
  [true, false, true, true, true, false, true, false, true, false, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true],
  [true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, false, true, false],
  [false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, false, true, false]]

def repWords : List (List Bool) := [[true],
  [false, true],
  [true, false],
  [false, true, false],
  [true, false, true],
  [false, true, false, true],
  [true, false, true, false],
  [false, true, false, true, false],
  [true, false, true, false, true],
  [true, false, true, true, true],
  [true, true, true, false, true],
  [false, true, false, true, false, true],
  [false, true, false, true, true, true],
  [false, true, true, true, false, true],
  [true, false, true, false, true, true],
  [true, false, true, true, false, true],
  [true, true, true, false, true, false],
  [false, true, false, true, false, true, true],
  [false, true, false, true, true, false, true],
  [false, true, true, true, false, true, false],
  [true, false, true, false, true, false, true],
  [true, false, true, false, true, true, true],
  [true, false, true, true, true, false, true],
  [true, true, true, false, true, false, true],
  [true, true, true, false, true, true, true],
  [false, true, false, true, false, true, false, true],
  [false, true, false, true, false, true, true, true],
  [false, true, false, true, true, true, false, true],
  [false, true, true, true, false, true, false, true],
  [false, true, true, true, false, true, true, true],
  [true, false, true, false, true, false, true, false],
  [true, false, true, false, true, true, false, true],
  [true, false, true, true, false, true, false, true],
  [true, false, true, true, false, true, true, true],
  [true, true, true, false, true, false, true, true],
  [true, true, true, false, true, true, false, true],
  [false, true, false, true, false, true, false, true, false],
  [false, true, false, true, false, true, true, false, true],
  [false, true, false, true, true, false, true, false, true],
  [false, true, false, true, true, false, true, true, true],
  [false, true, true, true, false, true, false, true, true],
  [false, true, true, true, false, true, true, false, true],
  [true, false, true, false, true, true, false, true, false],
  [true, false, true, false, true, true, true, false, true],
  [true, false, true, true, false, true, false, true, false],
  [true, false, true, true, true, false, true, false, true],
  [true, false, true, true, true, false, true, true, true],
  [true, true, true, false, true, false, true, false, true],
  [true, true, true, false, true, false, true, true, true],
  [true, true, true, false, true, true, true, false, true],
  [false, true, false, true, false, true, true, false, true, false],
  [false, true, false, true, false, true, true, true, false, true],
  [false, true, false, true, true, false, true, false, true, false],
  [false, true, false, true, true, true, false, true, false, true],
  [false, true, false, true, true, true, false, true, true, true],
  [false, true, true, true, false, true, false, true, false, true],
  [false, true, true, true, false, true, false, true, true, true],
  [false, true, true, true, false, true, true, true, false, true],
  [true, false, true, false, true, false, true, true, false, true],
  [true, false, true, true, false, true, false, true, false, true],
  [true, false, true, true, false, true, false, true, true, true],
  [true, false, true, true, false, true, true, true, false, true],
  [true, false, true, true, true, false, true, false, true, false],
  [true, true, true, false, true, true, false, true, true, true],
  [false, true, false, true, false, true, false, true, true, false, true],
  [false, true, false, true, true, false, true, false, true, false, true],
  [false, true, false, true, true, false, true, false, true, true, true],
  [false, true, false, true, true, false, true, true, true, false, true],
  [false, true, false, true, true, true, false, true, false, true, false],
  [false, true, true, true, false, true, true, false, true, true, true],
  [true, false, true, false, true, false, true, false, true, false, true],
  [true, false, true, false, true, false, true, true, false, true, false],
  [true, false, true, false, true, true, true, false, true, true, true],
  [true, false, true, true, false, true, false, true, false, true, true],
  [true, false, true, true, false, true, true, true, false, true, false],
  [true, false, true, true, true, false, true, false, true, false, true],
  [true, false, true, true, true, false, true, true, true, false, true],
  [true, true, true, false, true, false, true, true, true, false, true],
  [true, true, true, false, true, true, true, false, true, true, true],
  [false, true, false, true, false, true, false, true, false, true, false, true],
  [false, true, false, true, false, true, false, true, true, false, true, false],
  [false, true, false, true, false, true, true, true, false, true, true, true],
  [false, true, false, true, true, false, true, false, true, false, true, true],
  [false, true, false, true, true, false, true, true, true, false, true, false],
  [false, true, false, true, true, true, false, true, true, true, false, true],
  [false, true, true, true, false, true, false, true, true, true, false, true],
  [true, false, true, false, true, false, true, false, true, false, true, false],
  [true, false, true, false, true, false, true, true, false, true, false, true],
  [true, false, true, true, true, false, true, true, true, false, true, false],
  [true, true, true, false, true, false, true, false, true, true, false, true],
  [false, true, false, true, false, true, false, true, false, true, false, true, false],
  [false, true, false, true, true, true, false, true, true, true, false, true, false],
  [true, false, true, false, true, false, true, true, false, true, false, true, false],
  [true, false, true, false, true, false, true, true, true, false, true, false, true],
  [true, false, true, false, true, true, true, false, true, false, true, false, true],
  [true, false, true, true, true, false, true, false, true, true, true, false, true]]

/-- For `d` in `ds` and a generator `s`: the place of `d * s` (`ds`, then cells). -/

def dWit : List (Nat × Nat) := [(1, 144), (0, 225), (4, 431), (5, 386), (2, 359), (3, 458),
  (8, 279), (9, 171), (6, 198), (7, 252), (11, 404), (10, 332),
  (14, 3089), (15, 2630), (12, 2603), (13, 3116), (21, 1770), (19, 5443),
  (24, 2175), (17, 4984), (26, 2229), (16, 2211), (28, 4957), (30, 1797),
  (18, 1842), (32, 5470), (20, 1815), (31, 2716), (22, 5416), (37, 3957),
  (23, 2238), (27, 3175), (25, 4930), (41, 4605), (43, 2585), (39, 1806),
  (47, 4659), (29, 4641), (51, 3080), (35, 2247), (55, 3984), (33, 4029),
  (59, 3134), (34, 3071), (60, 4267), (61, 4993), (66, 4011), (36, 4002),
  (56, 3062), (67, 3601), (71, 2612), (38, 2594), (72, 3583), (73, 5461),
  (78, 4632), (40, 4668), (48, 2576), (79, 4222), (83, 3220), (42, 2648),
  (44, 3592), (45, 5452), (85, 3202), (86, 5425), (88, 377), (89, 3125),
  (46, 4614), (49, 4195), (93, 4939), (91, 4020), (95, 2698), (50, 3098),
  (52, 4258), (53, 5002), (97, 2689), (90, 4948), (99, 440), (100, 2621),
  (54, 3975), (57, 3547), (103, 5434), (101, 4650), (94, 4677), (58, 2680),
  (106, 1833), (62, 2662), (63, 4966), (112, 243), (64, 449), (65, 2639),
  (75, 5488), (69, 4623), (113, 1824), (68, 5479), (82, 3993), (70, 3157),
  (118, 2220), (74, 3148), (110, 153), (76, 341), (77, 3107), (81, 3966),
  (122, 2202), (80, 4975), (125, 3556), (128, 2671), (84, 2193), (121, 3184),
  (114, 3574), (127, 3610), (98, 234), (119, 3193), (87, 162), (92, 2184),
  (108, 4249), (133, 297), (134, 4213), (124, 3166), (96, 1779), (111, 2734),
  (135, 4240), (107, 2725), (102, 1788), (139, 180), (117, 2707), (104, 4231),
  (136, 288), (109, 4204), (105, 3211), (130, 270), (129, 189), (142, 323),
  (141, 350), (115, 216), (116, 3619), (120, 3565), (126, 207), (143, 413),
  (140, 467), (123, 261), (138, 368), (132, 422), (131, 395), (137, 314)]

/-- For each representative `r` and `b` in `vs`: the places of `r * b * s`. -/

def rw0 : List (Nat × Nat) := [(306, 2), (308, 164), (307, 438), (312, 2817), (314, 1233), (313, 1448), (309, 2979), (311, 1152), (310, 1283)]

def rw1 : List (Nat × Nat) := [(387, 3), (389, 236), (388, 375), (393, 3303), (395, 1026), (394, 1691), (390, 3465), (392, 945), (391, 1526)]

def rw2 : List (Nat × Nat) := [(144, 468), (146, 755), (145, 5769), (150, 2088), (152, 3425), (151, 1638), (147, 322), (149, 253), (148, 139)]

def rw3 : List (Nat × Nat) := [(225, 549), (227, 710), (226, 5319), (231, 2493), (233, 2975), (232, 1431), (228, 412), (230, 199), (229, 133)]

def rw4 : List (Nat × Nat) := [(630, 268), (632, 5771), (631, 1560), (636, 4218), (638, 733), (637, 2351), (633, 4865), (635, 6028), (634, 2284)]

def rw5 : List (Nat × Nat) := [(711, 223), (713, 5321), (712, 1353), (717, 3561), (719, 643), (718, 1937), (714, 5342), (716, 6775), (715, 1906)]

def rw6 : List (Nat × Nat) := [(468, 792), (470, 4304), (469, 6657), (474, 3870), (476, 1141), (475, 3554), (471, 587), (473, 2980), (472, 152)]

def rw7 : List (Nat × Nat) := [(549, 1035), (551, 3683), (550, 5955), (555, 4518), (557, 889), (556, 4202), (552, 542), (554, 3466), (553, 233)]

def rw8 : List (Nat × Nat) := [(1070, 1278), (1069, 6659), (1068, 6732), (1067, 5367), (1066, 584), (1065, 4287), (1064, 6348), (1063, 7188), (1062, 2196)]

def rw9 : List (Nat × Nat) := [(1284, 306), (1286, 3503), (1285, 753), (1281, 5357), (1283, 3676), (1282, 1066), (1278, 2655), (1280, 1546), (1279, 4538)]

def rw10 : List (Nat × Nat) := [(1440, 309), (1442, 3341), (1441, 3423), (1446, 3189), (1448, 1759), (1447, 4835), (1443, 7376), (1445, 7691), (1444, 4714)]

def rw11 : List (Nat × Nat) := [(854, 1521), (853, 5957), (852, 6030), (851, 4917), (850, 530), (849, 3648), (848, 7014), (847, 7476), (846, 1818)]

def rw12 : List (Nat × Nat) := [(1527, 387), (1529, 3053), (1528, 708), (1524, 4898), (1526, 4342), (1525, 850), (1521, 3141), (1523, 1294), (1522, 3881)]

def rw13 : List (Nat × Nat) := [(1683, 390), (1685, 2891), (1684, 2973), (1689, 2721), (1691, 1480), (1690, 4151), (1686, 7251), (1688, 7815), (1687, 4093)]

def rw14 : List (Nat × Nat) := [(879, 1845), (881, 6734), (880, 5916), (876, 1154), (878, 5248), (877, 424), (873, 1926), (875, 571), (874, 3161)]

def rw15 : List (Nat × Nat) := [(1642, 147), (1641, 2902), (1643, 1234), (1639, 3480), (1638, 3258), (1640, 6146), (1645, 5802), (1644, 5124), (1646, 6062)]

def rw16 : List (Nat × Nat) := [(954, 2007), (956, 7058), (955, 7619), (960, 6462), (962, 2572), (961, 2687), (957, 1235), (959, 1360), (958, 427)]

def rw17 : List (Nat × Nat) := [(1122, 2250), (1124, 6032), (1123, 6636), (1119, 947), (1121, 5734), (1120, 379), (1116, 2331), (1118, 481), (1117, 2666)]

def rw18 : List (Nat × Nat) := [(1435, 228), (1434, 3388), (1436, 1027), (1432, 3003), (1431, 2808), (1433, 6875), (1438, 5298), (1437, 5646), (1439, 6791)]

def rw19 : List (Nat × Nat) := [(1197, 2412), (1199, 6437), (1198, 7864), (1203, 6231), (1205, 2131), (1204, 3200), (1200, 1028), (1202, 1603), (1201, 382)]

def rw20 : List (Nat × Nat) := [(2574, 2282), (2576, 7505), (2575, 5886), (2580, 6780), (2582, 3765), (2581, 3281), (2577, 12), (2579, 1844), (2578, 3123)]

def rw21 : List (Nat × Nat) := [(2279, 630), (2278, 5918), (2277, 4302), (2285, 6608), (2284, 7529), (2283, 2582), (2282, 4842), (2281, 1148), (2280, 6720)]

def rw22 : List (Nat × Nat) := [(2352, 633), (2354, 3160), (2353, 1142), (2349, 4455), (2351, 4192), (2350, 7280), (2355, 5873), (2357, 6532), (2356, 5708)]

def rw23 : List (Nat × Nat) := [(2447, 2898), (2446, 7618), (2445, 7838), (2444, 7198), (2443, 1232), (2442, 7095), (2441, 7515), (2440, 6622), (2439, 4626)]

def rw24 : List (Nat × Nat) := [(2904, 265), (2906, 1640), (2905, 1725), (2901, 7212), (2903, 6457), (2902, 2443), (2898, 3576), (2900, 3463), (2899, 6278)]

def rw25 : List (Nat × Nat) := [(3060, 1904), (3062, 7163), (3061, 6579), (3066, 6015), (3068, 4386), (3067, 2768), (3063, 13), (3065, 2213), (3064, 2619)]

def rw26 : List (Nat × Nat) := [(1901, 711), (1900, 6638), (1899, 3681), (1907, 5861), (1906, 7295), (1905, 3068), (1904, 5328), (1903, 932), (1902, 6000)]

def rw27 : List (Nat × Nat) := [(1938, 714), (1940, 2665), (1939, 890), (1935, 3798), (1937, 4804), (1936, 7523), (1941, 6575), (1943, 6247), (1942, 5195)]

def rw28 : List (Nat × Nat) := [(2069, 3384), (2068, 7863), (2067, 7702), (2066, 7428), (2065, 1016), (2064, 6429), (2063, 7272), (2062, 5857), (2061, 4005)]

def rw29 : List (Nat × Nat) := [(3390, 220), (3392, 1433), (3391, 1518), (3387, 7409), (3389, 7069), (3388, 2065), (3384, 4251), (3386, 2941), (3385, 6500)]

def rw30 : List (Nat × Nat) := [(1764, 2611), (1766, 2194), (1765, 102), (1770, 6846), (1772, 5066), (1771, 3696), (1767, 7528), (1769, 6349), (1768, 800)]

def rw31 : List (Nat × Nat) := [(3546, 471), (3548, 4537), (3547, 734), (3552, 2544), (3554, 4168), (3553, 2960), (3549, 4241), (3551, 116), (3550, 2715)]

def rw32 : List (Nat × Nat) := [(3708, 3346), (3710, 3014), (3709, 6177), (3714, 4361), (3716, 3643), (3715, 2605), (3711, 7795), (3713, 6814), (3712, 5438)]

def rw33 : List (Nat × Nat) := [(3343, 428), (3342, 1447), (3344, 2530), (3340, 3531), (3339, 5607), (3341, 3716), (3346, 5745), (3345, 5526), (3347, 6872)]

def rw34 : List (Nat × Nat) := [(2094, 4032), (2096, 7837), (2095, 7879), (2091, 2531), (2093, 2818), (2092, 149), (2088, 4113), (2090, 1273), (2089, 4244)]

def rw35 : List (Nat × Nat) := [(3505, 425), (3504, 1282), (3506, 586), (3502, 1671), (3501, 4426), (3503, 5602), (3508, 3318), (3507, 6883), (3509, 5059)]

def rw36 : List (Nat × Nat) := [(2169, 3133), (2171, 1780), (2170, 92), (2175, 6090), (2177, 5525), (2176, 4326), (2172, 7294), (2174, 7015), (2173, 1043)]

def rw37 : List (Nat × Nat) := [(4194, 552), (4196, 3880), (4195, 644), (4200, 2157), (4202, 4789), (4201, 3419), (4197, 3611), (4199, 104), (4198, 3174)]

def rw38 : List (Nat × Nat) := [(4356, 2896), (4358, 3527), (4357, 6942), (4362, 3713), (4364, 4300), (4363, 3118), (4359, 7704), (4361, 6112), (4360, 4979)]

def rw39 : List (Nat × Nat) := [(2893, 383), (2892, 1690), (2894, 2161), (2890, 3027), (2889, 5157), (2891, 4364), (2896, 5268), (2895, 5076), (2897, 6143)]

def rw40 : List (Nat × Nat) := [(2499, 4680), (2501, 7701), (2500, 7652), (2496, 2162), (2498, 3304), (2497, 230), (2493, 4761), (2495, 994), (2494, 3614)]

def rw41 : List (Nat × Nat) := [(3055, 380), (3054, 1525), (3056, 541), (3052, 1410), (3051, 3760), (3053, 5143), (3058, 2841), (3057, 6163), (3059, 5518)]

def rw42 : List (Nat × Nat) := [(2655, 3221), (2657, 117), (2656, 3573), (2661, 1011), (2663, 6250), (2662, 1733), (2658, 1140), (2660, 1927), (2659, 1286)]

def rw43 : List (Nat × Nat) := [(4291, 1064), (4290, 6664), (4292, 1549), (4288, 2267), (4287, 538), (4289, 5338), (4285, 2244), (4284, 5029), (4286, 4378)]

def rw44 : List (Nat × Nat) := [(2736, 4923), (2738, 3256), (2737, 6424), (2742, 3117), (2744, 6728), (2743, 5496), (2739, 5609), (2741, 5803), (2740, 1367)]

def rw45 : List (Nat × Nat) := [(5166, 4542), (5168, 7540), (5167, 6263), (5172, 6644), (5174, 6894), (5173, 7422), (5169, 1992), (5171, 7439), (5170, 4148)]

def rw46 : List (Nat × Nat) := [(4539, 1284), (4541, 3553), (4540, 572), (4536, 6966), (4538, 4180), (4537, 5174), (4542, 3840), (4544, 6538), (4543, 7482)]

def rw47 : List (Nat × Nat) := [(4931, 4712), (4930, 5883), (4929, 7508), (4928, 7796), (4927, 2744), (4926, 4383), (4925, 17), (4924, 4004), (4923, 5426)]

def rw48 : List (Nat × Nat) := [(4709, 1440), (4708, 7878), (4707, 7056), (4715, 7174), (4714, 6335), (4713, 4927), (4712, 7353), (4711, 2525), (4710, 7763)]

def rw49 : List (Nat × Nat) := [(4836, 1443), (4838, 4243), (4837, 2573), (4833, 5670), (4835, 1978), (4834, 6986), (4839, 7492), (4841, 3913), (4840, 4466)]

def rw50 : List (Nat × Nat) := [(3141, 2699), (3143, 105), (3142, 4248), (3147, 1227), (3149, 6526), (3148, 1508), (3144, 888), (3146, 2332), (3145, 1529)]

def rw51 : List (Nat × Nat) := [(3652, 848), (3651, 5971), (3653, 1333), (3649, 1871), (3648, 601), (3650, 4861), (3646, 1803), (3645, 5506), (3647, 3721)]

def rw52 : List (Nat × Nat) := [(3222, 5409), (3224, 2797), (3223, 7108), (3228, 2604), (3230, 5990), (3229, 5010), (3225, 5159), (3227, 5299), (3226, 1610)]

def rw53 : List (Nat × Nat) := [(5652, 3885), (5654, 7288), (5653, 6521), (5658, 5906), (5660, 6192), (5659, 7201), (5655, 2379), (5657, 7115), (5656, 4823)]

def rw54 : List (Nat × Nat) := [(3882, 1527), (3884, 4201), (3883, 482), (3879, 6309), (3881, 4810), (3880, 5660), (3885, 4506), (3887, 6271), (3886, 7176)]

def rw55 : List (Nat × Nat) := [(5417, 4091), (5416, 6594), (5415, 7148), (5414, 7705), (5413, 3230), (5412, 3762), (5411, 19), (5410, 4670), (5409, 4949)]

def rw56 : List (Nat × Nat) := [(4088, 1683), (4087, 7651), (4086, 6435), (4094, 7480), (4093, 7010), (4092, 5413), (4091, 7267), (4090, 2147), (4089, 7744)]

def rw57 : List (Nat × Nat) := [(4152, 1686), (4154, 3613), (4153, 2132), (4149, 5175), (4151, 2401), (4150, 6374), (4155, 7141), (4157, 4597), (4156, 3845)]

def rw58 : List (Nat × Nat) := [(5895, 795), (5897, 6722), (5896, 582), (5901, 2292), (5903, 3659), (5902, 885), (5898, 5675), (5900, 5164), (5899, 7885)]

def rw59 : List (Nat × Nat) := [(3959, 6057), (3958, 6423), (3957, 5522), (3956, 7516), (3955, 2015), (3954, 6334), (3953, 4678), (3952, 54), (3951, 4992)]

def rw60 : List (Nat × Nat) := [(6063, 1642), (6065, 5279), (6064, 6909), (6060, 7055), (6062, 4384), (6061, 3955), (6057, 6794), (6059, 5989), (6058, 2228)]

def rw61 : List (Nat × Nat) := [(6138, 1645), (6140, 3038), (6139, 6825), (6144, 2893), (6146, 5768), (6145, 3786), (6141, 7638), (6143, 5407), (6142, 5683)]

def rw62 : List (Nat × Nat) := [(3789, 6219), (3791, 6364), (3790, 4577), (3795, 7666), (3797, 5120), (3796, 4911), (3792, 4179), (3794, 5871), (3793, 1934)]

def rw63 : List (Nat × Nat) := [(5773, 150), (5772, 637), (5774, 1153), (5770, 1614), (5769, 6151), (5771, 2791), (5776, 3369), (5775, 6853), (5777, 5113)]

def rw64 : List (Nat × Nat) := [(6624, 1038), (6626, 6002), (6625, 528), (6630, 1923), (6632, 4334), (6631, 1137), (6627, 5180), (6629, 5614), (6628, 7676)]

def rw65 : List (Nat × Nat) := [(4607, 6786), (4606, 7107), (4605, 5063), (4604, 7273), (4603, 2420), (4602, 7009), (4601, 3994), (4600, 46), (4599, 5460)]

def rw66 : List (Nat × Nat) := [(6792, 1435), (6794, 5792), (6793, 6216), (6789, 6398), (6791, 3763), (6790, 4603), (6786, 6065), (6788, 6727), (6787, 1796)]

def rw67 : List (Nat × Nat) := [(6867, 1438), (6869, 3497), (6868, 6132), (6873, 3343), (6875, 5309), (6874, 4398), (6870, 7895), (6872, 4885), (6871, 5224)]

def rw68 : List (Nat × Nat) := [(4437, 6477), (4439, 6994), (4438, 3902), (4443, 7866), (4445, 5633), (4444, 5379), (4440, 4809), (4442, 6573), (4441, 2339)]

def rw69 : List (Nat × Nat) := [(5323, 231), (5322, 718), (5324, 946), (5320, 1380), (5319, 6889), (5321, 3250), (5326, 2865), (5325, 6106), (5327, 5626)]

def rw70 : List (Nat × Nat) := [(7110, 3130), (7112, 7459), (7111, 1104), (7116, 5653), (7118, 4127), (7117, 3900), (7113, 5486), (7115, 4756), (7114, 7346)]

def rw71 : List (Nat × Nat) := [(4842, 7191), (4844, 6940), (4843, 3837), (4848, 641), (4850, 6742), (4849, 802), (4845, 1550), (4847, 3628), (4846, 2278)]

def rw72 : List (Nat × Nat) := [(6715, 2279), (6714, 5902), (6716, 739), (6721, 2624), (6720, 2758), (6722, 6811), (6718, 1049), (6717, 940), (6719, 4900)]

def rw73 : List (Nat × Nat) := [(5010, 4631), (5012, 5521), (5011, 7733), (5007, 5126), (5009, 3532), (5008, 2822), (5004, 1795), (5006, 4301), (5005, 3225)]

def rw74 : List (Nat × Nat) := [(5085, 3847), (5087, 5932), (5086, 7396), (5091, 5078), (5093, 3004), (5092, 1607), (5088, 3260), (5090, 5746), (5089, 2825)]

def rw75 : List (Nat × Nat) := [(6495, 5712), (6497, 4576), (6496, 6547), (6492, 3408), (6494, 3217), (6493, 986), (6489, 7584), (6491, 2398), (6490, 4490)]

def rw76 : List (Nat × Nat) := [(7272, 2355), (7274, 5677), (7273, 6266), (7278, 1911), (7280, 2180), (7279, 7590), (7275, 7146), (7277, 4600), (7276, 2068)]

def rw77 : List (Nat × Nat) := [(7099, 2441), (7098, 7596), (7100, 3412), (7096, 4751), (7095, 997), (7097, 7223), (7093, 4620), (7092, 6131), (7094, 3246)]

def rw78 : List (Nat × Nat) := [(6279, 2904), (6281, 2686), (6280, 1274), (6276, 7314), (6278, 1966), (6277, 3851), (6273, 5217), (6275, 3919), (6274, 5836)]

def rw79 : List (Nat × Nat) := [(7434, 2626), (7436, 7126), (7435, 843), (7440, 5167), (7442, 4784), (7441, 4575), (7437, 4964), (7439, 4072), (7438, 7553)]

def rw80 : List (Nat × Nat) := [(5328, 7433), (5330, 6175), (5329, 4503), (5334, 731), (5336, 6049), (5335, 1054), (5331, 1334), (5333, 4276), (5332, 1900)]

def rw81 : List (Nat × Nat) := [(5995, 1901), (5994, 6631), (5996, 685), (6001, 3128), (6000, 3235), (6002, 6073), (5998, 815), (5997, 1165), (5999, 5359)]

def rw82 : List (Nat × Nat) := [(5496, 4010), (5498, 5062), (5497, 7767), (5493, 5648), (5495, 3028), (5494, 3308), (5490, 2227), (5492, 3644), (5491, 2739)]

def rw83 : List (Nat × Nat) := [(5571, 4468), (5573, 6697), (5572, 7229), (5577, 5528), (5579, 3481), (5578, 1364), (5574, 2810), (5576, 5269), (5575, 3311)]

def rw84 : List (Nat × Nat) := [(7515, 1941), (7517, 5182), (7516, 6542), (7521, 2298), (7523, 1784), (7522, 7311), (7518, 7506), (7520, 3952), (7519, 2446)]

def rw85 : List (Nat × Nat) := [(6433, 2063), (6432, 7853), (6434, 2953), (6430, 4085), (6429, 1276), (6431, 7399), (6427, 3963), (6426, 6824), (6428, 2751)]

def rw86 : List (Nat × Nat) := [(5814, 6560), (5816, 2058), (5815, 4971), (5820, 2381), (5822, 6288), (5821, 3817), (5817, 1885), (5819, 6359), (5818, 2616)]

def rw87 : List (Nat × Nat) := [(7596, 6660), (7598, 3839), (7597, 6212), (7602, 969), (7604, 2451), (7603, 7698), (7599, 2523), (7601, 4038), (7600, 7097)]

def rw88 : List (Nat × Nat) := [(6300, 4683), (6302, 4007), (6301, 7008), (6306, 5842), (6308, 1828), (6307, 1051), (6303, 4191), (6305, 3841), (6304, 3878)]

def rw89 : List (Nat × Nat) := [(7885, 2010), (7884, 7762), (7886, 1230), (7891, 4722), (7890, 6440), (7892, 2100), (7888, 4460), (7887, 6941), (7889, 5895)]

def rw90 : List (Nat × Nat) := [(6543, 5840), (6545, 2481), (6544, 5475), (6549, 1994), (6551, 6492), (6550, 4492), (6546, 2326), (6548, 6980), (6547, 3138)]

def rw91 : List (Nat × Nat) := [(6948, 4035), (6950, 4628), (6949, 6333), (6954, 6598), (6956, 2215), (6955, 817), (6951, 4803), (6953, 4507), (6952, 4526)]

def rw92 : List (Nat × Nat) := [(7191, 7730), (7193, 2440), (7192, 1712), (7197, 7066), (7199, 4042), (7198, 2909), (7194, 5649), (7196, 5673), (7195, 4850)]

def rw93 : List (Nat × Nat) := [(7825, 5547), (7824, 4951), (7826, 3737), (7822, 7366), (7821, 2462), (7823, 2110), (7828, 1693), (7827, 4691), (7829, 7847)]

def rw94 : List (Nat × Nat) := [(7726, 4376), (7725, 5079), (7727, 5428), (7723, 2524), (7722, 7199), (7724, 2012), (7729, 7626), (7728, 1477), (7730, 4070)]

def rw95 : List (Nat × Nat) := [(7417, 5169), (7416, 5354), (7418, 5118), (7423, 2080), (7422, 1514), (7424, 7800), (7420, 4690), (7419, 3395), (7421, 6445)]

def repWit : List (List (Nat × Nat)) := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8, rw9, rw10, rw11,
  rw12, rw13, rw14, rw15, rw16, rw17, rw18, rw19, rw20, rw21, rw22, rw23,
  rw24, rw25, rw26, rw27, rw28, rw29, rw30, rw31, rw32, rw33, rw34, rw35,
  rw36, rw37, rw38, rw39, rw40, rw41, rw42, rw43, rw44, rw45, rw46, rw47,
  rw48, rw49, rw50, rw51, rw52, rw53, rw54, rw55, rw56, rw57, rw58, rw59,
  rw60, rw61, rw62, rw63, rw64, rw65, rw66, rw67, rw68, rw69, rw70, rw71,
  rw72, rw73, rw74, rw75, rw76, rw77, rw78, rw79, rw80, rw81, rw82, rw83,
  rw84, rw85, rw86, rw87, rw88, rw89, rw90, rw91, rw92, rw93, rw94, rw95]

def col2 : List Nat := [1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0,
  0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0]

def col6 : List Nat := [3, 0, 0, 3, 4, 5, 3, 2, 5, 5, 1, 4, 4, 0, 0, 2, 1, 5, 4, 2, 4, 3, 0, 3, 4, 4, 5, 1, 2, 3, 1, 2,
  1, 2, 2, 5, 5, 0, 3, 2, 1, 0, 2, 4, 3, 2, 5, 5, 4, 1, 1, 0, 3, 2, 5, 4, 4, 5, 3, 3, 1, 4, 1, 4,
  0, 1, 2, 1, 4, 0, 0, 0, 2, 3, 5, 0, 1, 4, 0, 5, 3, 5, 2, 1, 5, 3, 0, 2, 5, 3, 2, 3, 1, 4, 0, 1]

/-- A row `(x, y, z, h, a, b)`: `rep x * v h * rep y = v a * rep z * v b`. -/

abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat

def l2_000 : List Row := [(1, 22, 30, 8, 2, 5), (2, 19, 67, 3, 3, 8), (7, 41, 10, 6, 7, 3), (10, 83, 22, 3, 0, 8),
  (13, 78, 31, 2, 5, 8), (14, 51, 37, 2, 3, 8), (15, 70, 53, 1, 8, 5), (16, 30, 32, 7, 5, 3),
  (19, 27, 45, 4, 7, 1), (22, 16, 34, 7, 7, 1), (27, 60, 50, 7, 8, 0), (28, 40, 71, 5, 6, 7),
  (30, 2, 51, 5, 8, 1), (31, 82, 76, 8, 2, 7), (32, 37, 60, 4, 4, 6), (33, 65, 92, 8, 3, 5),
  (34, 15, 19, 2, 5, 2), (37, 87, 82, 4, 2, 8), (39, 95, 41, 1, 8, 1), (40, 67, 69, 8, 2, 8),
  (41, 1, 39, 7, 6, 6), (42, 62, 94, 7, 3, 3), (45, 45, 72, 8, 4, 2), (49, 90, 2, 8, 7, 7),
  (50, 49, 16, 1, 3, 5), (51, 7, 90, 4, 4, 1), (53, 32, 15, 8, 1, 1), (60, 53, 49, 5, 3, 0),
  (62, 92, 87, 8, 2, 8), (64, 33, 1, 2, 1, 7), (65, 94, 13, 6, 6, 4), (66, 14, 7, 1, 6, 5),
  (67, 72, 62, 6, 4, 6), (69, 28, 83, 8, 7, 5), (70, 42, 86, 8, 7, 6), (71, 50, 70, 4, 7, 2),
  (72, 71, 14, 7, 6, 6), (75, 39, 75, 4, 4, 8), (76, 75, 27, 7, 3, 5), (78, 86, 33, 6, 6, 0),
  (82, 13, 95, 7, 5, 2), (83, 69, 66, 0, 0, 0), (86, 34, 64, 6, 8, 1), (87, 31, 65, 4, 0, 1),
  (90, 76, 78, 7, 6, 7), (92, 66, 42, 2, 2, 4), (94, 64, 28, 1, 8, 1), (95, 10, 40, 4, 4, 7)]

def l2_001 : List Row := [(1, 13, 43, 2, 1, 4), (2, 16, 4, 6, 1, 4), (7, 2, 6, 6, 8, 1), (10, 32, 88, 2, 0, 6),
  (13, 39, 57, 3, 4, 2), (14, 33, 17, 2, 5, 2), (15, 83, 23, 2, 8, 7), (16, 66, 26, 3, 3, 6),
  (19, 95, 18, 5, 5, 7), (22, 42, 73, 5, 4, 1), (27, 19, 56, 6, 3, 8), (28, 49, 35, 8, 5, 4),
  (30, 50, 61, 5, 6, 6), (31, 65, 36, 4, 5, 8), (32, 92, 93, 7, 5, 5), (33, 90, 91, 7, 2, 2),
  (34, 75, 12, 1, 7, 8), (37, 53, 55, 0, 8, 2), (39, 82, 74, 7, 2, 3), (40, 7, 48, 5, 1, 3),
  (41, 71, 5, 1, 1, 3), (42, 86, 59, 1, 5, 0), (45, 67, 77, 8, 8, 8), (49, 62, 80, 3, 0, 7),
  (50, 37, 89, 4, 3, 2), (51, 51, 24, 1, 3, 5), (53, 22, 9, 8, 5, 8), (60, 41, 58, 2, 1, 1),
  (62, 15, 52, 4, 7, 6), (64, 31, 38, 1, 4, 7), (65, 69, 25, 6, 2, 1), (66, 76, 85, 6, 6, 7),
  (67, 60, 79, 8, 4, 8), (69, 30, 29, 7, 8, 6), (70, 87, 8, 0, 5, 4), (71, 34, 84, 8, 1, 1),
  (72, 45, 68, 8, 5, 1), (75, 27, 81, 0, 4, 8), (76, 10, 46, 5, 6, 3), (78, 70, 20, 5, 8, 4),
  (82, 78, 47, 8, 7, 7), (83, 64, 63, 7, 0, 7), (86, 1, 11, 1, 7, 6), (87, 28, 44, 7, 1, 8),
  (90, 72, 3, 2, 8, 5), (92, 94, 54, 0, 1, 1), (94, 14, 0, 3, 2, 2), (95, 40, 21, 5, 8, 8)]

def l2_010 : List Row := [(1, 25, 49, 1, 2, 8), (2, 8, 62, 3, 6, 0), (7, 5, 30, 5, 2, 5), (10, 55, 45, 6, 2, 6),
  (13, 77, 2, 8, 1, 4), (14, 89, 92, 4, 1, 6), (15, 44, 69, 4, 2, 2), (16, 80, 60, 4, 7, 0),
  (19, 56, 13, 4, 5, 4), (22, 24, 1, 0, 4, 7), (27, 26, 72, 3, 0, 1), (28, 11, 86, 0, 6, 2),
  (30, 61, 39, 4, 5, 4), (31, 23, 65, 5, 4, 1), (32, 73, 53, 6, 3, 0), (33, 35, 87, 8, 4, 2),
  (34, 38, 64, 8, 0, 7), (37, 54, 66, 4, 3, 1), (39, 48, 40, 0, 2, 5), (40, 17, 50, 0, 3, 7),
  (41, 47, 10, 6, 0, 8), (42, 3, 37, 3, 5, 1), (45, 81, 67, 3, 8, 6), (49, 52, 95, 4, 3, 2),
  (50, 63, 22, 4, 0, 7), (51, 46, 78, 2, 5, 4), (53, 59, 94, 6, 0, 5), (60, 9, 70, 8, 2, 0),
  (62, 4, 19, 6, 3, 3), (64, 58, 41, 0, 8, 2), (65, 57, 33, 4, 2, 3), (66, 85, 34, 6, 2, 0),
  (67, 36, 90, 0, 8, 8), (69, 29, 82, 0, 1, 3), (70, 6, 31, 4, 4, 8), (71, 88, 7, 6, 7, 4),
  (72, 43, 51, 4, 5, 7), (75, 93, 28, 8, 8, 4), (76, 0, 27, 0, 2, 6), (78, 91, 71, 6, 7, 2),
  (82, 12, 15, 7, 4, 7), (83, 20, 76, 1, 5, 0), (86, 84, 83, 7, 7, 1), (87, 18, 75, 5, 5, 0),
  (90, 21, 16, 0, 0, 3), (92, 79, 32, 6, 3, 4), (94, 68, 14, 7, 5, 0), (95, 74, 42, 8, 5, 7)]

def l2_011 : List Row := [(1, 68, 11, 7, 5, 0), (2, 57, 20, 6, 3, 4), (7, 17, 36, 5, 5, 0), (10, 84, 52, 1, 6, 2),
  (13, 18, 58, 1, 6, 8), (14, 73, 77, 8, 2, 6), (15, 8, 59, 4, 3, 8), (16, 0, 29, 4, 8, 7),
  (19, 74, 21, 3, 7, 8), (22, 56, 85, 6, 4, 3), (27, 6, 68, 4, 2, 1), (28, 23, 81, 2, 7, 4),
  (30, 81, 91, 1, 4, 6), (31, 59, 74, 6, 0, 8), (32, 24, 48, 8, 0, 5), (33, 38, 61, 7, 1, 3),
  (34, 79, 79, 4, 2, 3), (37, 93, 80, 5, 3, 6), (39, 91, 57, 1, 5, 2), (40, 4, 3, 7, 8, 4),
  (41, 20, 8, 6, 5, 8), (42, 52, 56, 7, 2, 5), (45, 85, 9, 2, 6, 7), (49, 44, 46, 5, 8, 0),
  (50, 63, 0, 3, 2, 4), (51, 55, 4, 6, 5, 4), (53, 61, 55, 1, 3, 7), (60, 46, 84, 7, 2, 3),
  (62, 5, 88, 2, 3, 3), (64, 29, 44, 2, 0, 6), (65, 11, 73, 1, 7, 8), (66, 26, 6, 0, 3, 0),
  (67, 54, 5, 2, 6, 2), (69, 77, 43, 2, 0, 3), (70, 3, 47, 1, 5, 5), (71, 21, 23, 0, 4, 2),
  (72, 47, 89, 4, 5, 3), (75, 48, 24, 4, 0, 6), (76, 36, 63, 5, 1, 5), (78, 35, 54, 1, 5, 1),
  (82, 9, 26, 6, 6, 5), (83, 58, 93, 4, 1, 0), (86, 43, 35, 4, 1, 0), (87, 12, 38, 3, 0, 2),
  (90, 25, 12, 1, 5, 3), (92, 89, 25, 8, 1, 0), (94, 88, 17, 8, 4, 0), (95, 80, 18, 1, 6, 5)]

def l2_100 : List Row := [(0, 69, 31, 2, 5, 2), (3, 83, 14, 8, 2, 0), (4, 67, 39, 4, 5, 0), (5, 42, 27, 8, 1, 1),
  (6, 50, 64, 8, 2, 4), (8, 10, 28, 6, 5, 6), (9, 49, 10, 8, 8, 5), (11, 16, 69, 4, 1, 3),
  (12, 64, 1, 3, 6, 1), (17, 90, 41, 0, 4, 6), (18, 7, 67, 1, 3, 5), (20, 45, 49, 3, 2, 1),
  (21, 75, 2, 5, 7, 7), (23, 37, 33, 4, 4, 2), (24, 1, 95, 7, 4, 4), (25, 51, 94, 1, 8, 1),
  (26, 62, 60, 2, 4, 4), (29, 27, 92, 3, 1, 2), (35, 66, 30, 8, 7, 4), (36, 65, 75, 5, 7, 7),
  (38, 95, 19, 1, 1, 0), (43, 30, 40, 2, 8, 1), (44, 71, 65, 1, 2, 1), (46, 87, 90, 8, 6, 1),
  (47, 41, 53, 5, 7, 7), (48, 82, 45, 2, 0, 6), (52, 86, 37, 3, 0, 8), (54, 60, 62, 7, 0, 8),
  (55, 34, 13, 0, 0, 3), (56, 28, 86, 6, 6, 2), (57, 31, 82, 5, 8, 0), (58, 39, 22, 1, 0, 3),
  (59, 19, 70, 1, 0, 1), (61, 22, 87, 2, 5, 8), (63, 33, 51, 1, 3, 2), (68, 13, 72, 6, 4, 8),
  (73, 94, 76, 8, 1, 0), (74, 92, 42, 0, 5, 3), (77, 76, 78, 6, 5, 4), (79, 14, 16, 7, 4, 7),
  (80, 53, 32, 4, 6, 8), (81, 15, 83, 1, 4, 1), (84, 40, 66, 2, 3, 0), (85, 78, 50, 2, 7, 3),
  (88, 70, 7, 3, 5, 7), (89, 72, 71, 6, 6, 5), (91, 32, 15, 4, 4, 4), (93, 2, 34, 5, 2, 5)]

def l2_101 : List Row := [(0, 60, 52, 3, 1, 7), (3, 95, 85, 8, 8, 0), (4, 10, 5, 8, 3, 8), (5, 16, 74, 1, 6, 8),
  (6, 67, 18, 8, 5, 6), (8, 86, 24, 8, 3, 0), (9, 49, 91, 4, 8, 4), (11, 87, 47, 7, 0, 2),
  (12, 94, 88, 4, 0, 2), (17, 53, 77, 3, 7, 8), (18, 39, 35, 4, 8, 0), (20, 30, 29, 2, 8, 0),
  (21, 15, 11, 1, 5, 1), (23, 78, 63, 1, 4, 8), (24, 75, 93, 8, 0, 1), (25, 41, 61, 6, 7, 5),
  (26, 64, 59, 7, 3, 7), (29, 28, 36, 8, 2, 3), (35, 69, 43, 3, 1, 2), (36, 33, 20, 2, 4, 6),
  (38, 72, 84, 6, 2, 8), (43, 32, 38, 0, 4, 4), (44, 13, 23, 4, 0, 8), (46, 83, 79, 2, 3, 6),
  (47, 66, 57, 3, 2, 8), (48, 45, 12, 4, 2, 4), (52, 34, 4, 4, 8, 5), (54, 71, 3, 0, 3, 0),
  (55, 27, 9, 3, 8, 5), (56, 37, 73, 7, 4, 6), (57, 70, 8, 0, 1, 7), (58, 22, 21, 4, 4, 1),
  (59, 51, 81, 8, 4, 1), (61, 62, 17, 5, 5, 8), (63, 40, 26, 3, 4, 7), (68, 19, 46, 1, 2, 8),
  (73, 82, 48, 0, 1, 3), (74, 7, 6, 2, 6, 2), (77, 14, 58, 1, 0, 3), (79, 76, 54, 8, 0, 7),
  (80, 50, 25, 0, 5, 7), (81, 92, 89, 3, 5, 2), (84, 42, 56, 1, 2, 5), (85, 2, 44, 8, 1, 3),
  (88, 1, 68, 2, 2, 7), (89, 31, 55, 6, 0, 1), (91, 90, 0, 5, 7, 1), (93, 65, 80, 4, 6, 1)]

def l2_110 : List Row := [(0, 0, 14, 8, 0, 5), (3, 91, 87, 8, 2, 6), (4, 85, 32, 4, 2, 0), (5, 47, 45, 3, 7, 8),
  (6, 38, 92, 5, 5, 8), (8, 3, 71, 5, 2, 6), (9, 79, 90, 2, 2, 1), (11, 89, 41, 4, 7, 3),
  (12, 43, 13, 2, 6, 2), (17, 6, 2, 7, 1, 4), (18, 8, 67, 5, 7, 1), (20, 23, 95, 1, 4, 6),
  (21, 58, 10, 2, 0, 7), (23, 52, 70, 1, 8, 0), (24, 88, 75, 2, 2, 8), (25, 35, 65, 4, 3, 0),
  (26, 61, 49, 7, 4, 4), (29, 9, 28, 4, 4, 5), (35, 17, 1, 4, 3, 8), (36, 4, 60, 4, 0, 4),
  (38, 80, 94, 5, 0, 7), (43, 93, 72, 4, 1, 3), (44, 77, 50, 0, 4, 4), (46, 44, 37, 1, 3, 2),
  (47, 5, 82, 8, 0, 8), (48, 81, 30, 5, 7, 5), (52, 59, 42, 3, 3, 4), (54, 54, 39, 4, 6, 6),
  (55, 56, 64, 6, 8, 1), (56, 21, 51, 6, 0, 1), (57, 48, 69, 8, 1, 4), (58, 74, 33, 8, 1, 5),
  (59, 36, 22, 2, 7, 1), (61, 26, 27, 2, 7, 0), (63, 68, 86, 8, 1, 5), (68, 12, 40, 7, 4, 2),
  (73, 55, 78, 7, 6, 0), (74, 57, 31, 8, 4, 2), (77, 63, 83, 5, 2, 2), (79, 73, 16, 7, 2, 2),
  (80, 20, 34, 1, 1, 1), (81, 18, 7, 3, 8, 4), (84, 24, 62, 6, 8, 1), (85, 84, 53, 5, 5, 6),
  (88, 11, 19, 2, 3, 2), (89, 29, 15, 3, 2, 2), (91, 25, 66, 5, 5, 5), (93, 46, 76, 3, 4, 8)]

def l2_111 : List Row := [(0, 5, 6, 2, 5, 4), (3, 43, 57, 2, 2, 8), (4, 6, 84, 8, 1, 7), (5, 54, 74, 2, 0, 3),
  (6, 68, 36, 1, 0, 6), (8, 9, 9, 5, 7, 4), (9, 79, 29, 5, 0, 7), (11, 85, 73, 2, 0, 2),
  (12, 0, 8, 5, 6, 4), (17, 8, 17, 1, 8, 3), (18, 23, 11, 5, 7, 1), (20, 25, 3, 6, 8, 7),
  (21, 36, 48, 5, 8, 0), (23, 18, 55, 6, 2, 3), (24, 80, 5, 0, 8, 6), (25, 48, 18, 5, 6, 8),
  (26, 88, 23, 8, 2, 6), (29, 89, 80, 1, 2, 7), (35, 47, 46, 7, 6, 7), (36, 52, 59, 2, 5, 1),
  (38, 29, 26, 6, 6, 5), (43, 74, 25, 6, 5, 1), (44, 38, 43, 1, 6, 8), (46, 3, 88, 0, 0, 0),
  (47, 24, 44, 5, 3, 5), (48, 26, 63, 4, 6, 6), (52, 11, 38, 2, 2, 3), (54, 55, 4, 5, 5, 2),
  (55, 81, 91, 0, 0, 2), (56, 17, 61, 1, 4, 4), (57, 21, 24, 1, 1, 6), (58, 58, 35, 0, 4, 2),
  (59, 12, 54, 7, 0, 8), (61, 77, 12, 8, 4, 8), (63, 93, 81, 4, 0, 2), (68, 84, 79, 2, 0, 5),
  (73, 35, 58, 7, 1, 1), (74, 73, 20, 1, 0, 1), (77, 46, 21, 1, 0, 6), (79, 57, 56, 1, 0, 5),
  (80, 61, 47, 8, 7, 1), (81, 91, 93, 4, 8, 7), (84, 44, 0, 0, 1, 0), (85, 59, 52, 7, 3, 1),
  (88, 20, 68, 6, 5, 7), (89, 4, 77, 0, 8, 3), (91, 56, 89, 3, 3, 6), (93, 63, 85, 3, 8, 5)]

def l6_00 : List Row := [(1, 37, 69, 2, 7, 1), (2, 1, 13, 8, 4, 0), (13, 2, 1, 0, 0, 6), (14, 78, 14, 3, 8, 1),
  (22, 41, 22, 0, 7, 3), (37, 75, 86, 1, 1, 0), (41, 69, 51, 5, 7, 4), (51, 94, 41, 3, 4, 8),
  (64, 51, 37, 8, 6, 0), (69, 64, 94, 2, 1, 5), (70, 13, 70, 0, 2, 1), (71, 14, 75, 2, 6, 3),
  (75, 86, 71, 7, 0, 1), (78, 70, 64, 4, 2, 2), (86, 22, 78, 5, 8, 7), (94, 71, 2, 8, 5, 1)]

def l6_01 : List Row := [(1, 76, 92, 4, 2, 3), (2, 60, 32, 2, 3, 0), (13, 40, 40, 3, 4, 5), (14, 95, 95, 2, 1, 6),
  (22, 27, 16, 0, 3, 3), (37, 65, 30, 4, 7, 8), (41, 16, 27, 1, 0, 4), (51, 10, 83, 8, 5, 6),
  (64, 83, 49, 6, 6, 5), (69, 92, 60, 7, 6, 7), (70, 49, 65, 6, 2, 7), (71, 32, 62, 8, 7, 1),
  (75, 67, 10, 2, 4, 5), (78, 30, 67, 2, 2, 5), (86, 62, 76, 0, 2, 1), (94, 50, 50, 8, 3, 6)]

def l6_02 : List Row := [(1, 31, 33, 5, 4, 1), (2, 66, 34, 3, 3, 4), (13, 33, 15, 4, 4, 1), (14, 39, 72, 2, 8, 2),
  (22, 45, 82, 0, 2, 3), (37, 72, 90, 6, 7, 5), (41, 19, 42, 5, 1, 1), (51, 42, 45, 2, 2, 1),
  (64, 28, 7, 6, 4, 6), (69, 7, 53, 0, 0, 8), (70, 90, 28, 3, 2, 4), (71, 15, 66, 4, 5, 7),
  (75, 53, 39, 4, 1, 6), (78, 87, 87, 1, 8, 2), (86, 82, 19, 5, 1, 2), (94, 34, 31, 3, 1, 1)]

def l6_03 : List Row := [(1, 29, 73, 1, 5, 4), (2, 80, 85, 8, 0, 1), (13, 6, 91, 8, 6, 4), (14, 38, 23, 6, 0, 0),
  (22, 58, 58, 1, 5, 2), (37, 0, 6, 2, 1, 5), (41, 59, 29, 4, 8, 1), (51, 52, 0, 2, 3, 1),
  (64, 89, 59, 8, 0, 1), (69, 3, 44, 2, 5, 2), (70, 23, 38, 8, 0, 5), (71, 85, 80, 1, 2, 3),
  (75, 44, 89, 2, 4, 4), (78, 91, 21, 5, 6, 3), (86, 73, 3, 1, 6, 2), (94, 21, 52, 2, 6, 0)]

def l6_04 : List Row := [(1, 56, 25, 1, 2, 5), (2, 11, 48, 7, 5, 7), (13, 4, 56, 4, 7, 7), (14, 43, 18, 0, 2, 8),
  (22, 24, 55, 5, 0, 1), (37, 12, 24, 6, 2, 2), (41, 25, 11, 7, 3, 8), (51, 61, 12, 7, 7, 1),
  (64, 55, 77, 3, 7, 7), (69, 63, 4, 1, 1, 4), (70, 77, 93, 2, 0, 2), (71, 18, 63, 5, 5, 8),
  (75, 20, 61, 4, 5, 4), (78, 48, 68, 3, 8, 1), (86, 93, 20, 6, 1, 4), (94, 68, 43, 2, 5, 3)]

def l6_05 : List Row := [(1, 9, 81, 8, 7, 7), (2, 81, 54, 6, 3, 5), (13, 35, 5, 0, 0, 0), (14, 84, 88, 0, 6, 8),
  (22, 47, 74, 1, 6, 8), (37, 46, 8, 2, 3, 5), (41, 54, 79, 0, 4, 0), (51, 88, 46, 6, 5, 2),
  (64, 57, 26, 6, 3, 7), (69, 79, 84, 3, 1, 6), (70, 26, 35, 3, 4, 1), (71, 74, 57, 3, 3, 5),
  (75, 17, 36, 1, 0, 5), (78, 36, 17, 7, 0, 5), (86, 8, 9, 8, 6, 4), (94, 5, 47, 3, 1, 8)]

def l6_10 : List Row := [(10, 37, 50, 4, 4, 8), (16, 78, 92, 6, 7, 5), (27, 2, 62, 3, 1, 0), (30, 14, 27, 7, 4, 4),
  (32, 41, 10, 1, 8, 7), (40, 64, 65, 3, 4, 2), (49, 13, 67, 7, 8, 8), (50, 86, 60, 5, 0, 1),
  (60, 75, 40, 8, 2, 6), (62, 1, 49, 4, 3, 8), (65, 51, 83, 3, 4, 7), (67, 94, 30, 3, 4, 1),
  (76, 71, 32, 3, 8, 2), (83, 22, 95, 2, 8, 3), (92, 70, 76, 2, 6, 3), (95, 69, 16, 1, 7, 0)]

def l6_11 : List Row := [(10, 16, 19, 8, 3, 4), (16, 83, 34, 5, 6, 3), (27, 50, 87, 3, 0, 4), (30, 27, 42, 6, 5, 8),
  (32, 62, 82, 8, 5, 4), (40, 67, 53, 4, 2, 1), (49, 76, 15, 4, 6, 7), (50, 95, 28, 8, 2, 5),
  (60, 10, 66, 1, 1, 1), (62, 40, 33, 8, 3, 3), (65, 49, 31, 1, 8, 5), (67, 92, 90, 7, 1, 2),
  (76, 30, 39, 1, 3, 5), (83, 60, 72, 5, 1, 4), (92, 65, 7, 0, 8, 6), (95, 32, 45, 6, 8, 1)]

def l6_12 : List Row := [(10, 28, 3, 3, 0, 4), (16, 39, 52, 2, 4, 8), (27, 90, 23, 3, 3, 1), (30, 72, 44, 4, 8, 8),
  (32, 7, 73, 2, 3, 0), (40, 53, 59, 1, 3, 5), (49, 42, 80, 4, 6, 3), (50, 31, 58, 2, 3, 2),
  (60, 82, 21, 8, 4, 3), (62, 45, 29, 4, 6, 0), (65, 66, 91, 5, 5, 0), (67, 15, 38, 1, 6, 1),
  (76, 87, 6, 4, 6, 0), (83, 19, 85, 7, 0, 2), (92, 33, 0, 5, 1, 5), (95, 34, 89, 3, 8, 7)]

def l6_13 : List Row := [(10, 6, 55, 7, 7, 7), (16, 85, 4, 1, 6, 2), (27, 23, 18, 4, 4, 1), (30, 59, 93, 8, 1, 2),
  (32, 38, 63, 7, 2, 3), (40, 58, 12, 4, 1, 7), (49, 73, 24, 8, 5, 1), (50, 21, 61, 4, 3, 8),
  (60, 80, 43, 1, 3, 6), (62, 44, 25, 5, 1, 4), (65, 3, 56, 8, 0, 6), (67, 29, 48, 1, 5, 1),
  (76, 0, 68, 1, 2, 7), (83, 91, 77, 3, 2, 8), (92, 52, 11, 8, 5, 2), (95, 89, 20, 1, 1, 0)]

def l6_14 : List Row := [(10, 24, 46, 5, 4, 7), (16, 55, 5, 0, 0, 0), (27, 12, 79, 6, 6, 1), (30, 68, 47, 1, 0, 5),
  (32, 93, 54, 2, 5, 6), (40, 63, 57, 3, 4, 2), (49, 4, 84, 8, 8, 1), (50, 11, 74, 2, 6, 0),
  (60, 61, 26, 8, 5, 5), (62, 56, 88, 5, 6, 2), (65, 20, 9, 0, 3, 1), (67, 43, 8, 3, 0, 0),
  (76, 77, 35, 8, 0, 6), (83, 18, 36, 1, 5, 3), (92, 48, 17, 7, 2, 6), (95, 25, 81, 7, 7, 5)]

def l6_15 : List Row := [(10, 57, 78, 2, 3, 2), (16, 79, 94, 6, 3, 0), (27, 35, 22, 3, 8, 3), (30, 54, 37, 6, 4, 2),
  (32, 26, 86, 7, 4, 2), (40, 88, 64, 0, 6, 0), (49, 84, 2, 0, 6, 0), (50, 17, 14, 0, 8, 1),
  (60, 81, 75, 2, 6, 7), (62, 9, 70, 1, 2, 8), (65, 46, 1, 4, 1, 4), (67, 8, 71, 1, 0, 6),
  (76, 36, 41, 0, 0, 8), (83, 5, 13, 3, 7, 6), (92, 74, 69, 6, 5, 7), (95, 47, 51, 7, 0, 7)]

def l6_20 : List Row := [(7, 1, 42, 6, 1, 6), (15, 94, 31, 2, 6, 5), (19, 14, 87, 4, 3, 1), (28, 86, 15, 7, 2, 5),
  (31, 70, 66, 2, 6, 4), (33, 75, 90, 7, 8, 8), (34, 22, 33, 5, 2, 0), (39, 78, 45, 2, 0, 5),
  (42, 71, 82, 7, 7, 1), (45, 64, 28, 4, 3, 7), (53, 51, 53, 2, 2, 7), (66, 2, 72, 7, 1, 6),
  (72, 37, 19, 3, 3, 8), (82, 41, 34, 6, 8, 4), (87, 13, 39, 7, 5, 2), (90, 69, 7, 7, 6, 3)]

def l6_21 : List Row := [(7, 10, 0, 4, 1, 8), (15, 67, 3, 3, 0, 4), (19, 30, 38, 7, 7, 3), (28, 95, 80, 1, 2, 1),
  (31, 83, 85, 6, 3, 6), (33, 40, 73, 0, 8, 1), (34, 76, 6, 8, 8, 5), (39, 16, 44, 4, 4, 1),
  (42, 49, 52, 5, 5, 8), (45, 50, 29, 6, 7, 8), (53, 32, 58, 0, 0, 5), (66, 62, 23, 7, 7, 2),
  (72, 65, 91, 3, 5, 5), (82, 27, 89, 4, 6, 0), (87, 60, 21, 4, 2, 3), (90, 92, 59, 0, 0, 8)]

def l6_22 : List Row := [(7, 72, 20, 2, 3, 8), (15, 42, 12, 0, 5, 4), (19, 34, 93, 0, 7, 2), (28, 31, 61, 2, 8, 6),
  (31, 28, 77, 6, 6, 0), (33, 66, 24, 8, 4, 1), (34, 33, 68, 6, 2, 0), (39, 19, 63, 8, 7, 8),
  (42, 7, 48, 6, 2, 2), (45, 53, 43, 5, 4, 5), (53, 15, 56, 5, 5, 6), (66, 82, 4, 2, 0, 6),
  (72, 87, 55, 4, 6, 5), (82, 45, 11, 2, 7, 6), (87, 90, 18, 4, 7, 4), (90, 39, 25, 0, 4, 7)]

def l6_23 : List Row := [(7, 29, 9, 4, 6, 5), (15, 58, 47, 3, 8, 5), (19, 21, 8, 3, 3, 6), (28, 3, 84, 2, 6, 0),
  (31, 0, 54, 1, 2, 1), (33, 73, 35, 4, 7, 4), (34, 44, 5, 5, 2, 8), (39, 23, 74, 5, 1, 3),
  (42, 52, 26, 4, 0, 2), (45, 38, 36, 7, 1, 8), (53, 89, 57, 1, 3, 2), (66, 59, 88, 6, 2, 0),
  (72, 91, 46, 7, 8, 7), (82, 85, 79, 5, 6, 8), (87, 80, 17, 5, 6, 7), (90, 6, 81, 8, 1, 7)]

def l6_24 : List Row := [(7, 93, 75, 0, 2, 7), (15, 24, 14, 3, 6, 4), (19, 18, 71, 3, 6, 0), (28, 61, 13, 0, 4, 4),
  (31, 25, 94, 2, 4, 3), (33, 63, 2, 6, 6, 2), (34, 11, 1, 6, 0, 0), (39, 4, 64, 8, 8, 7),
  (42, 68, 51, 7, 8, 0), (45, 20, 41, 2, 5, 2), (53, 12, 69, 8, 7, 4), (66, 48, 70, 4, 8, 0),
  (72, 56, 78, 5, 0, 6), (82, 55, 22, 6, 4, 2), (87, 43, 37, 2, 4, 2), (90, 77, 86, 8, 0, 8)]

def l6_25 : List Row := [(7, 36, 76, 3, 7, 8), (15, 9, 92, 2, 1, 2), (19, 35, 16, 2, 7, 2), (28, 46, 32, 1, 2, 6),
  (31, 74, 40, 1, 4, 1), (33, 81, 50, 5, 7, 1), (34, 17, 67, 8, 0, 1), (39, 47, 60, 4, 7, 6),
  (42, 26, 62, 3, 8, 2), (45, 84, 10, 1, 1, 3), (53, 8, 95, 0, 1, 0), (66, 57, 65, 1, 1, 8),
  (72, 5, 83, 8, 3, 6), (82, 88, 27, 2, 5, 6), (87, 54, 30, 4, 8, 5), (90, 79, 49, 0, 6, 2)]

def l6_30 : List Row := [(0, 51, 91, 7, 1, 1), (3, 75, 73, 2, 4, 1), (6, 78, 0, 4, 8, 1), (21, 2, 58, 1, 2, 7),
  (23, 41, 23, 7, 1, 1), (29, 22, 89, 7, 5, 2), (38, 70, 21, 2, 6, 3), (44, 64, 85, 2, 0, 8),
  (52, 1, 44, 6, 0, 5), (58, 69, 3, 6, 5, 1), (59, 71, 6, 4, 1, 6), (73, 94, 59, 1, 1, 4),
  (80, 37, 38, 2, 4, 7), (85, 86, 80, 6, 2, 2), (89, 14, 52, 1, 2, 6), (91, 13, 29, 4, 3, 5)]

def l6_31 : List Row := [(0, 50, 18, 4, 8, 4), (3, 67, 56, 7, 1, 6), (6, 95, 63, 1, 5, 6), (21, 76, 24, 2, 4, 1),
  (23, 62, 4, 7, 4, 1), (29, 83, 55, 2, 2, 7), (38, 16, 61, 7, 1, 6), (44, 60, 93, 6, 2, 0),
  (52, 40, 48, 4, 6, 0), (58, 27, 68, 1, 3, 6), (59, 32, 11, 6, 6, 7), (73, 49, 77, 0, 2, 6),
  (80, 10, 20, 4, 1, 3), (85, 30, 25, 8, 4, 1), (89, 65, 43, 3, 4, 4), (91, 92, 12, 4, 3, 6)]

def l6_32 : List Row := [(0, 28, 47, 6, 0, 0), (3, 72, 9, 1, 4, 5), (6, 42, 54, 5, 1, 2), (21, 66, 88, 1, 3, 5),
  (23, 53, 26, 8, 0, 0), (29, 19, 35, 5, 5, 7), (38, 90, 46, 2, 3, 2), (44, 87, 17, 8, 5, 1),
  (52, 34, 74, 5, 4, 1), (58, 7, 79, 7, 8, 3), (59, 15, 36, 2, 0, 4), (73, 33, 81, 1, 5, 4),
  (80, 45, 57, 4, 8, 6), (85, 31, 5, 7, 8, 7), (89, 39, 84, 4, 0, 8), (91, 82, 8, 2, 3, 4)]

def l6_33 : List Row := [(0, 91, 71, 2, 3, 1), (3, 58, 86, 5, 3, 2), (6, 73, 78, 6, 1, 2), (21, 38, 64, 0, 2, 3),
  (23, 23, 41, 4, 6, 3), (29, 52, 22, 6, 0, 6), (38, 29, 13, 4, 0, 1), (44, 44, 69, 5, 3, 1),
  (52, 3, 94, 3, 1, 4), (58, 21, 70, 2, 1, 5), (59, 80, 14, 8, 1, 3), (73, 6, 1, 4, 7, 1),
  (80, 0, 51, 7, 0, 1), (85, 59, 2, 8, 2, 7), (89, 89, 75, 1, 8, 0), (91, 85, 37, 5, 4, 5)]

def l6_34 : List Row := [(0, 93, 40, 3, 2, 8), (3, 77, 10, 4, 1, 8), (6, 18, 50, 6, 5, 2), (21, 48, 76, 5, 1, 4),
  (23, 55, 60, 3, 6, 1), (29, 63, 95, 5, 1, 3), (38, 20, 49, 4, 2, 6), (44, 25, 67, 2, 5, 2),
  (52, 61, 92, 8, 7, 5), (58, 4, 30, 3, 1, 8), (59, 68, 27, 5, 1, 5), (73, 24, 65, 8, 0, 0),
  (80, 56, 83, 8, 3, 3), (85, 43, 62, 4, 3, 8), (89, 12, 16, 3, 7, 4), (91, 11, 32, 6, 1, 4)]

def l6_35 : List Row := [(0, 54, 82, 1, 5, 3), (3, 81, 66, 8, 2, 5), (6, 36, 28, 2, 8, 6), (21, 46, 39, 5, 1, 7),
  (23, 5, 45, 1, 1, 1), (29, 74, 72, 4, 6, 6), (38, 47, 42, 8, 0, 3), (44, 57, 33, 5, 7, 4),
  (52, 79, 53, 0, 5, 2), (58, 88, 87, 2, 4, 5), (59, 9, 19, 4, 3, 0), (73, 35, 90, 6, 1, 8),
  (80, 8, 7, 4, 6, 0), (85, 84, 31, 3, 5, 7), (89, 17, 15, 6, 1, 8), (91, 26, 34, 2, 6, 2)]

def l6_40 : List Row := [(4, 22, 68, 8, 8, 1), (11, 86, 56, 4, 5, 7), (12, 70, 11, 1, 8, 1), (18, 64, 63, 6, 4, 5),
  (20, 71, 43, 7, 6, 0), (24, 78, 12, 6, 7, 2), (25, 37, 61, 6, 3, 0), (43, 1, 20, 1, 5, 3),
  (48, 2, 77, 2, 8, 7), (55, 13, 48, 2, 4, 5), (56, 75, 4, 0, 0, 0), (61, 51, 25, 1, 7, 1),
  (63, 14, 24, 6, 3, 8), (68, 69, 55, 5, 8, 2), (77, 94, 18, 8, 4, 4), (93, 41, 93, 7, 3, 8)]

def l6_41 : List Row := [(4, 62, 17, 4, 7, 2), (11, 60, 88, 3, 8, 7), (12, 50, 54, 7, 1, 1), (18, 95, 84, 2, 4, 6),
  (20, 49, 9, 3, 8, 3), (24, 32, 8, 0, 0, 0), (25, 30, 57, 6, 8, 1), (43, 10, 74, 8, 7, 6),
  (48, 27, 35, 4, 3, 6), (55, 65, 5, 8, 3, 6), (56, 67, 46, 7, 1, 4), (61, 40, 81, 3, 3, 2),
  (63, 76, 79, 1, 4, 4), (68, 16, 26, 1, 7, 7), (77, 83, 47, 1, 5, 1), (93, 92, 36, 2, 7, 7)]

def l6_42 : List Row := [(4, 31, 69, 0, 1, 3), (11, 39, 14, 4, 8, 3), (12, 15, 13, 0, 0, 0), (18, 82, 41, 0, 7, 2),
  (20, 90, 1, 1, 7, 5), (24, 72, 86, 6, 3, 3), (25, 28, 64, 2, 4, 0), (43, 33, 51, 5, 7, 5),
  (48, 7, 71, 5, 2, 4), (55, 87, 75, 2, 1, 0), (56, 66, 94, 5, 7, 5), (61, 34, 2, 0, 0, 0),
  (63, 45, 22, 3, 2, 7), (68, 42, 37, 8, 1, 8), (77, 53, 70, 4, 0, 5), (93, 19, 78, 6, 2, 4)]

def l6_43 : List Row := [(4, 85, 49, 5, 2, 2), (11, 59, 16, 1, 5, 3), (12, 89, 27, 7, 2, 5), (18, 3, 60, 8, 8, 4),
  (20, 23, 92, 3, 7, 8), (24, 0, 40, 7, 8, 7), (25, 58, 62, 2, 1, 0), (43, 29, 30, 1, 6, 1),
  (48, 44, 95, 2, 0, 7), (55, 21, 50, 1, 2, 7), (56, 91, 83, 1, 2, 2), (61, 80, 76, 1, 6, 6),
  (63, 6, 10, 6, 3, 5), (68, 52, 32, 2, 7, 0), (77, 73, 67, 4, 4, 1), (93, 38, 65, 8, 7, 6)]

def l6_44 : List Row := [(4, 12, 82, 2, 4, 7), (11, 77, 34, 8, 8, 1), (12, 25, 19, 1, 8, 5), (18, 93, 90, 2, 1, 2),
  (20, 11, 39, 8, 0, 5), (24, 24, 87, 2, 1, 6), (25, 56, 31, 3, 1, 4), (43, 61, 33, 8, 1, 3),
  (48, 55, 45, 4, 7, 5), (55, 20, 42, 1, 3, 0), (56, 63, 53, 6, 7, 5), (61, 43, 28, 4, 0, 1),
  (63, 48, 66, 6, 2, 2), (68, 4, 7, 5, 4, 2), (77, 18, 15, 3, 2, 2), (93, 68, 72, 2, 0, 0)]

def l6_45 : List Row := [(4, 84, 23, 5, 7, 4), (11, 46, 89, 7, 2, 6), (12, 54, 91, 7, 1, 7), (18, 26, 59, 7, 3, 2),
  (20, 79, 0, 0, 8, 4), (24, 74, 21, 6, 2, 2), (25, 81, 52, 8, 4, 8), (43, 47, 44, 7, 0, 1),
  (48, 88, 6, 3, 6, 5), (55, 8, 58, 0, 8, 8), (56, 17, 73, 6, 6, 7), (61, 35, 85, 6, 8, 1),
  (63, 5, 29, 4, 4, 0), (68, 36, 38, 7, 4, 4), (77, 57, 80, 2, 8, 1), (93, 9, 3, 5, 3, 4)]

def l6_50 : List Row := [(5, 1, 9, 8, 1, 7), (8, 69, 54, 8, 3, 0), (9, 78, 8, 3, 6, 2), (17, 64, 36, 3, 7, 3),
  (26, 2, 5, 0, 0, 0), (35, 70, 88, 0, 2, 5), (36, 71, 81, 1, 3, 0), (46, 86, 74, 1, 2, 2),
  (47, 75, 57, 4, 6, 4), (54, 51, 35, 8, 3, 3), (57, 22, 26, 8, 5, 4), (74, 41, 47, 1, 1, 5),
  (79, 13, 79, 0, 1, 1), (81, 37, 46, 2, 1, 0), (84, 94, 17, 2, 7, 3), (88, 14, 84, 6, 0, 6)]

def l6_51 : List Row := [(5, 27, 51, 1, 8, 3), (8, 76, 2, 4, 3, 6), (9, 92, 70, 6, 4, 6), (17, 67, 94, 5, 6, 0),
  (26, 50, 41, 0, 8, 8), (35, 62, 22, 3, 2, 7), (36, 40, 64, 6, 5, 8), (46, 95, 14, 5, 6, 4),
  (47, 65, 69, 0, 8, 3), (54, 32, 71, 8, 2, 8), (57, 83, 13, 7, 2, 1), (74, 60, 86, 0, 7, 7),
  (79, 30, 1, 1, 3, 0), (81, 16, 37, 7, 5, 4), (84, 10, 78, 1, 4, 5), (88, 49, 75, 7, 7, 1)]

def l6_52 : List Row := [(5, 42, 50, 5, 1, 8), (8, 45, 32, 3, 7, 1), (9, 15, 67, 1, 1, 1), (17, 87, 92, 4, 7, 2),
  (26, 82, 30, 6, 3, 6), (35, 90, 95, 0, 8, 5), (36, 72, 10, 8, 3, 3), (46, 7, 40, 2, 4, 1),
  (47, 33, 60, 8, 7, 5), (54, 28, 76, 8, 6, 1), (57, 39, 27, 5, 6, 1), (74, 53, 83, 8, 1, 5),
  (79, 19, 65, 1, 0, 1), (81, 31, 62, 6, 3, 5), (84, 66, 16, 0, 1, 2), (88, 34, 49, 2, 5, 0)]

def l6_53 : List Row := [(5, 44, 28, 6, 0, 5), (8, 85, 82, 2, 0, 2), (9, 23, 45, 8, 1, 2), (17, 80, 31, 2, 0, 1),
  (26, 21, 33, 1, 5, 8), (35, 73, 7, 3, 7, 3), (36, 91, 53, 2, 4, 1), (46, 6, 87, 6, 0, 5),
  (47, 0, 90, 2, 8, 2), (54, 52, 72, 0, 4, 1), (57, 38, 34, 2, 3, 8), (74, 89, 39, 3, 3, 7),
  (79, 58, 19, 6, 8, 4), (81, 3, 66, 8, 1, 2), (84, 29, 42, 4, 1, 7), (88, 59, 15, 5, 3, 5)]

def l6_54 : List Row := [(5, 11, 52, 3, 0, 4), (8, 77, 73, 6, 3, 2), (9, 18, 21, 3, 1, 7), (17, 20, 85, 7, 6, 4),
  (26, 56, 80, 4, 4, 6), (35, 25, 38, 1, 8, 7), (36, 55, 29, 7, 6, 1), (46, 63, 6, 2, 7, 6),
  (47, 24, 91, 7, 5, 1), (54, 43, 3, 5, 1, 5), (57, 68, 44, 6, 1, 7), (74, 4, 23, 2, 5, 1),
  (79, 48, 59, 6, 5, 7), (81, 12, 58, 4, 6, 0), (84, 93, 0, 6, 2, 2), (88, 61, 89, 6, 7, 5)]

def l6_55 : List Row := [(5, 36, 56, 4, 7, 3), (8, 81, 11, 4, 0, 3), (9, 84, 93, 0, 6, 3), (17, 57, 43, 7, 7, 1),
  (26, 9, 48, 3, 7, 3), (35, 79, 55, 1, 2, 5), (36, 46, 4, 5, 5, 6), (46, 54, 77, 8, 0, 2),
  (47, 8, 63, 5, 5, 3), (54, 5, 24, 2, 8, 8), (57, 47, 12, 5, 4, 4), (74, 74, 20, 6, 3, 0),
  (79, 26, 18, 1, 8, 4), (81, 88, 68, 1, 2, 0), (84, 35, 61, 1, 4, 8), (88, 17, 25, 8, 5, 3)]

def rows2 (a b c : Nat) : List Row :=
  match a, b, c with
  | 0, 0, 0 => l2_000
  | 0, 0, 1 => l2_001
  | 0, 1, 0 => l2_010
  | 0, 1, 1 => l2_011
  | 1, 0, 0 => l2_100
  | 1, 0, 1 => l2_101
  | 1, 1, 0 => l2_110
  | 1, 1, 1 => l2_111
  | _, _, _ => []

def rows6 (a b : Nat) : List Row :=
  match a, b with
  | 0, 0 => l6_00
  | 0, 1 => l6_01
  | 0, 2 => l6_02
  | 0, 3 => l6_03
  | 0, 4 => l6_04
  | 0, 5 => l6_05
  | 1, 0 => l6_10
  | 1, 1 => l6_11
  | 1, 2 => l6_12
  | 1, 3 => l6_13
  | 1, 4 => l6_14
  | 1, 5 => l6_15
  | 2, 0 => l6_20
  | 2, 1 => l6_21
  | 2, 2 => l6_22
  | 2, 3 => l6_23
  | 2, 4 => l6_24
  | 2, 5 => l6_25
  | 3, 0 => l6_30
  | 3, 1 => l6_31
  | 3, 2 => l6_32
  | 3, 3 => l6_33
  | 3, 4 => l6_34
  | 3, 5 => l6_35
  | 4, 0 => l6_40
  | 4, 1 => l6_41
  | 4, 2 => l6_42
  | 4, 3 => l6_43
  | 4, 4 => l6_44
  | 4, 5 => l6_45
  | 5, 0 => l6_50
  | 5, 1 => l6_51
  | 5, 2 => l6_52
  | 5, 3 => l6_53
  | 5, 4 => l6_54
  | 5, 5 => l6_55
  | _, _ => []

/-- Blocks `(p, q, s, colour pq, colour qs, colour ps)`. -/
def b4 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0, 1, 2, 0, 1, 0), (0, 1, 3, 1, 0, 0), (0, 2, 3, 1, 1, 1), (1, 2, 3, 0, 0, 1)]

/-- Blocks `(p, q, s, colour pq, colour qs, colour ps)`. -/
def b6 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0, 1, 2, 0, 0, 1), (0, 1, 3, 1, 1, 0), (0, 2, 4, 0, 1, 0), (0, 4, 5, 1, 0, 0),
  (0, 3, 5, 1, 0, 1), (1, 3, 4, 0, 1, 0), (1, 4, 5, 1, 1, 0), (1, 2, 5, 1, 0, 1),
  (2, 3, 4, 0, 0, 0), (2, 3, 5, 1, 1, 1)]

/-- Blocks `(p, q, s, colour pq, colour qs, colour ps)`. -/
def b5 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0, 1, 3, 0, 4, 4), (0, 1, 2, 1, 0, 1), (0, 1, 3, 2, 3, 5), (0, 1, 4, 3, 3, 0),
  (0, 1, 4, 4, 5, 3), (0, 1, 2, 5, 4, 3), (0, 2, 3, 0, 0, 0), (0, 2, 4, 2, 5, 1),
  (0, 3, 4, 2, 2, 4), (0, 2, 3, 5, 4, 3), (0, 3, 4, 1, 1, 2), (0, 2, 4, 4, 1, 5),
  (1, 2, 4, 1, 0, 1), (2, 3, 4, 1, 3, 4), (1, 2, 4, 5, 3, 2), (1, 2, 3, 2, 5, 1),
  (1, 3, 4, 2, 4, 0), (1, 2, 3, 3, 3, 0), (1, 3, 4, 5, 5, 4), (2, 3, 4, 2, 0, 2)]

/-- Blocks `(p, q, s, colour pq, colour qs, colour ps)`. -/
def b8 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0, 1, 7, 0, 2, 2), (0, 1, 6, 1, 2, 3), (0, 1, 3, 2, 3, 5), (0, 1, 3, 3, 0, 3),
  (0, 1, 7, 4, 5, 3), (0, 2, 4, 0, 4, 4), (0, 2, 6, 1, 0, 1), (0, 2, 6, 2, 3, 5),
  (0, 2, 4, 5, 2, 1), (0, 5, 6, 0, 2, 2), (0, 3, 5, 2, 0, 2), (0, 2, 5, 4, 0, 4),
  (0, 4, 5, 5, 0, 5), (0, 5, 7, 3, 4, 1), (0, 3, 6, 1, 5, 0), (0, 4, 7, 2, 2, 4),
  (0, 3, 7, 4, 1, 5), (0, 3, 4, 0, 0, 0), (0, 1, 4, 5, 4, 3), (0, 2, 6, 3, 1, 4),
  (0, 5, 7, 1, 5, 0), (1, 2, 6, 3, 4, 1), (1, 2, 5, 0, 2, 2), (2, 3, 7, 3, 0, 3),
  (2, 3, 7, 1, 3, 4), (1, 2, 3, 2, 5, 1), (2, 4, 7, 3, 4, 1), (1, 2, 4, 5, 1, 0),
  (2, 3, 4, 0, 5, 5), (2, 3, 5, 2, 5, 1), (1, 2, 5, 1, 3, 4), (2, 5, 7, 4, 2, 0),
  (2, 3, 4, 4, 2, 0), (2, 5, 6, 5, 3, 2), (1, 2, 7, 4, 2, 0), (2, 6, 7, 5, 0, 5),
  (1, 5, 7, 1, 0, 1), (1, 4, 5, 1, 2, 3), (4, 6, 7, 2, 1, 3), (1, 5, 6, 5, 4, 3),
  (1, 4, 6, 5, 5, 4), (4, 5, 6, 1, 0, 1), (3, 5, 6, 3, 1, 4), (4, 5, 7, 5, 1, 0),
  (3, 5, 6, 4, 5, 3), (1, 3, 4, 2, 1, 3), (3, 4, 5, 4, 3, 1), (4, 6, 7, 0, 5, 5),
  (3, 6, 7, 0, 2, 2), (1, 6, 7, 0, 4, 4), (3, 6, 7, 2, 3, 5), (1, 3, 5, 4, 2, 0),
  (1, 4, 6, 2, 3, 5), (1, 3, 7, 5, 4, 3), (3, 4, 6, 3, 4, 1), (4, 5, 7, 4, 3, 1)]

end HPA.M11Data

end
