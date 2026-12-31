-- SPDX-License-Identifier: GPL-3.0-only
module

public import HPA.M11Check

/-! # The kernel checks that the cells of `M11` are free and distinct

Kept apart from `HPA/M11Check.lean` to bound the memory of each file. -/

@[expose] public noncomputable section

namespace HPA

namespace Mathieu11

open M11Data

def freeOk (r : Nat) : Bool :=
  vs.all fun a => vs.all fun b => comp a (comp r b) != r || (a == id0 && b == id0)

theorem chk_free0 : ((reps.drop 0).take 16).all freeOk = true := by decide +kernel

theorem chk_free1 : ((reps.drop 16).take 16).all freeOk = true := by decide +kernel

theorem chk_free2 : ((reps.drop 32).take 16).all freeOk = true := by decide +kernel

theorem chk_free3 : ((reps.drop 48).take 16).all freeOk = true := by decide +kernel

theorem chk_free4 : ((reps.drop 64).take 16).all freeOk = true := by decide +kernel

theorem chk_free5 : ((reps.drop 80).take 16).all freeOk = true := by decide +kernel

theorem chk_free : reps.all freeOk = true := by
  have step : ∀ n, (reps.take n).all freeOk = true → ((reps.drop n).take 16).all freeOk = true →
      (reps.take (n + 16)).all freeOk = true := fun n h h' => by
    rw [List.take_add, List.all_append, h, h']
    rfl
  have h := step 80 (step 64 (step 48 (step 32 (step 16 (step 0 rfl chk_free0) chk_free1) chk_free2)
    chk_free3) chk_free4) chk_free5
  rwa [List.take_of_length_le (show reps.length ≤ 80 + 16 by decide +kernel)] at h

def cellList (r : Nat) : List Nat := vs.flatMap fun a => vs.map fun b => comp a (comp r b)

/-- The least code in the cell of `r`. -/
def key (r : Nat) : Nat := (cellList r).foldl min r

/-- The values of `key` on `reps` (the least code in each `V r V`, checked below). -/
def keyTab : List Nat := [78523045795, 78225365620, 104529540250, 97050051415, 109426451590, 93005816680,
  105614894500, 96001624435, 82837144930, 82318030420, 99961381765, 86799509890,
  86560319635, 112611128425, 83343479845, 101607233170, 87647921530, 88222356265,
  113652308050, 83857058215, 80084567095, 113974133365, 96760052290, 1281937126720,
  110168065315, 79348196170, 100487410345, 104867383090, 1269792393520, 92214540580,
  91960277635, 79897770085, 113066469160, 83090711110, 108052900405, 1277069322880,
  109608871780, 78772848265, 101270784550, 88421855800, 90842564425, 1261012551520,
  112868874550, 1281302626420, 112282973575, 100975404115, 108301550170, 87838328485,
  1272271499365, 1251053237920, 99763787080, 1269504172195, 99377236330, 113319052180,
  91439522455, 84361242745, 1263881658505, 1255042295920, 142696875940, 78994712920,
  109037901895, 144524743495, 143466837400, 1251572535370, 142900554355, 79518004630,
  92411500090, 143757038650, 144052799830, 1256452362295, 114176828995, 108492306040,
  1264926217360, 95370749845, 96406644025, 1278397919320, 95180772520, 105036468835,
  1260449382550, 100288309300, 91041122470, 1272999023440, 104210049625, 105800694085,
  103704859510, 97231671940, 88737331030, 87283702375, 95656572970, 84060428170,
  83569822360, 104041063975, 144227661445, 108790313890, 92669387890, 143134074985]

theorem chk_key0 : ((reps.drop 0).take 16).map key = (keyTab.drop 0).take 16 := by decide +kernel

theorem chk_key1 : ((reps.drop 16).take 16).map key = (keyTab.drop 16).take 16 := by decide +kernel

theorem chk_key2 : ((reps.drop 32).take 16).map key = (keyTab.drop 32).take 16 := by decide +kernel

theorem chk_key3 : ((reps.drop 48).take 16).map key = (keyTab.drop 48).take 16 := by decide +kernel

theorem chk_key4 : ((reps.drop 64).take 16).map key = (keyTab.drop 64).take 16 := by decide +kernel

theorem chk_key5 : ((reps.drop 80).take 16).map key = (keyTab.drop 80).take 16 := by decide +kernel

theorem chk_key : (reps.map key).Nodup := by
  have step : ∀ n, (reps.take n).map key = keyTab.take n →
      ((reps.drop n).take 16).map key = (keyTab.drop n).take 16 →
      (reps.take (n + 16)).map key = keyTab.take (n + 16) := fun n h h' => by
    rw [List.take_add, List.take_add, List.map_append, h, h']
  have h := step 80 (step 64 (step 48 (step 32 (step 16 (step 0 rfl chk_key0) chk_key1) chk_key2)
    chk_key3) chk_key4) chk_key5
  have l1 : reps.length ≤ 80 + 16 := by decide +kernel
  have l2 : keyTab.length ≤ 80 + 16 := by decide +kernel
  rw [List.take_of_length_le l1, List.take_of_length_le l2] at h
  rw [h]
  unfold keyTab
  decide +kernel

end Mathieu11

end HPA

end
