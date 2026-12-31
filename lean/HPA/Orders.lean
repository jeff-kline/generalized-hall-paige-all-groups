-- SPDX-License-Identifier: GPL-3.0-only
module

public import Mathlib.Tactic.NormNum

/-! # Orders of the 26 sporadic groups

The numbers are data typed from the standard tables; this file does not prove that any group has these
orders. Each equals the stated prime factorization and is divisible by twelve. -/

@[expose] public section

namespace HPA

/-- The orders of the sporadic simple groups, in increasing order. -/
def sporadicOrders : List ℕ :=
  [7920, 95040, 175560, 443520, 604800, 10200960, 44352000, 50232960, 244823040, 898128000,
   4030387200, 145926144000, 448345497600, 460815505920, 495766656000, 42305421312000,
   64561751654400, 273030912000000, 51765179004000000, 90745943887872000, 4089470473293004800,
   4157776806543360000, 86775571046077562880, 1255205709190661721292800,
   4154781481226426191177580544000000, 808017424794512875886459904961710757005754368000000000]

theorem sporadicOrders_length : sporadicOrders.length = 26 := by decide

theorem sporadicOrders_nodup : sporadicOrders.Nodup := by decide

/-- Every sporadic order is divisible by twelve. -/
theorem twelve_dvd_sporadicOrders : ∀ n ∈ sporadicOrders, 12 ∣ n := by decide

/-- The same numbers from their prime factorizations (a check against typing errors). -/
theorem sporadicOrders_factorization : sporadicOrders =
  [2^4 * 3^2 * 5 * 11,
   2^6 * 3^3 * 5 * 11,
   2^3 * 3 * 5 * 7 * 11 * 19,
   2^7 * 3^2 * 5 * 7 * 11,
   2^7 * 3^3 * 5^2 * 7,
   2^7 * 3^2 * 5 * 7 * 11 * 23,
   2^9 * 3^2 * 5^3 * 7 * 11,
   2^7 * 3^5 * 5 * 17 * 19,
   2^10 * 3^3 * 5 * 7 * 11 * 23,
   2^7 * 3^6 * 5^3 * 7 * 11,
   2^10 * 3^3 * 5^2 * 7^3 * 17,
   2^14 * 3^3 * 5^3 * 7 * 13 * 29,
   2^13 * 3^7 * 5^2 * 7 * 11 * 13,
   2^9 * 3^4 * 5 * 7^3 * 11 * 19 * 31,
   2^10 * 3^7 * 5^3 * 7 * 11 * 23,
   2^18 * 3^6 * 5^3 * 7 * 11 * 23,
   2^17 * 3^9 * 5^2 * 7 * 11 * 13,
   2^14 * 3^6 * 5^6 * 7 * 11 * 19,
   2^8 * 3^7 * 5^6 * 7 * 11 * 31 * 37 * 67,
   2^15 * 3^10 * 5^3 * 7^2 * 13 * 19 * 31,
   2^18 * 3^13 * 5^2 * 7 * 11 * 13 * 17 * 23,
   2^21 * 3^9 * 5^4 * 7^2 * 11 * 13 * 23,
   2^21 * 3^3 * 5 * 7 * 11^3 * 23 * 29 * 31 * 37 * 43,
   2^21 * 3^16 * 5^2 * 7^3 * 11 * 13 * 17 * 23 * 29,
   2^41 * 3^13 * 5^6 * 7^2 * 11 * 13 * 17 * 19 * 23 * 31 * 47,
   2^46 * 3^20 * 5^9 * 7^6 * 11^2 * 13^3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71] := by
  norm_num [sporadicOrders]

/-- The numerical inequality for the Monster used in the paper. -/
theorem monster_inequality : 2048 * 2370830336 ^ 3 > 27143910000 ^ 3 := by norm_num

end HPA

end
