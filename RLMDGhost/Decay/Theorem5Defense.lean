import RLMDGhost.Decay.Basic
import RLMDGhost.Tightness.Theorem5

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

/-!
# Decay defense against the Theorem 5 witness

The Theorem 5 (Goldfish, `η = 1`) attack lands on the *same* view `view5` used
here: at the reorg slot 5 the Goldfish window `[4, 4]` has hard-expired `v0`'s
slot-2 vote for the honest `bA`, leaving a `1–1` tie (`weight_bA_reorg5`,
`weight_bB_reorg5`) that the adversarial tiebreak resolves to `bB`
(`fcVB_reorg5`).

Under a decay kernel there is no window: `v0`'s slot-2 vote for `bA` is still
counted, merely aged (age 3). The decayed latest votes at slot 5 are

* `v0 ↦ (bA, age 3)` — the vote the Goldfish window expired,
* `v1 ↦ (bA, age 1)`,
* `v2 ↦ (bB, age 1)`,

so `dweight w bA = w 3 + w 1` strictly exceeds `dweight w bB = w 1` as soon as
`w 3 > 0` — the **minimal hypothesis**: strict positivity of the kernel at the
expired vote's age. Neither antitonicity nor positivity at any other age is
needed, and the surplus holds *with the adversarial tiebreak toward `bB` still
in force* (`dfc` mirrors `fcVB`). Hence for every `DecayKernel` the decayed
fork choice outputs `bA` at the attack slot, and the reorg step
`fcVB view5 1 5 = bB` of the Theorem 5 witness does not go through
(`theorem5_attack_neutralized`).
-/

namespace RLMDGhost

namespace Decay

open Tightness Tightness.Blk

/-! ## The decayed latest votes on `view5` at the attack slot 5 -/

/-- `v0`'s slot-2 `bA` vote — hard-expired by the Goldfish window — is counted
by the decayed extraction, at age `5 − 2 = 3`. -/
theorem dvote5_v0 {u : V3} (h : u.val = 0) :
    dvoteOf view5 5 u = some (bA, 3) := by
  unfold dvoteOf
  show dvote1 (view5).1 (tab5 u) 5 = some (bA, 3)
  have hT2 : tab5 u 2 = {bA} := by
    unfold tab5
    rw [if_neg (by omega : ¬ (2:ℕ) ≤ 1), if_pos h, if_pos rfl]
  have hL : (2:ℕ) ∈ cand (tab5 u) 5 5 := by
    rw [mem_cand]
    refine ⟨by omega, by omega, ?_⟩
    rw [hT2]
    exact Finset.singleton_ne_empty bA
  have hmax : ∀ u' ∈ cand (tab5 u) 5 5, u' ≤ 2 := by
    intro u' hu'
    rw [mem_cand] at hu'
    obtain ⟨hlt, -, hne⟩ := hu'
    by_contra hgt
    apply hne
    show tab5 u u' = ∅
    unfold tab5
    rw [if_neg (by omega : ¬ u' ≤ 1), if_pos h, if_neg (by omega : ¬ u' = 2)]
  have h5 := dvote1_eq_some (K := (view5).1) hL hmax hT2 okBlk_bA_view5
  rw [h5, show (5:ℕ) - 2 = 3 from rfl]

/-- `v1` votes `bA` at slot 4; its decayed counted vote is `bA` at age 1. -/
theorem dvote5_v1 {u : V3} (h : u.val = 1) :
    dvoteOf view5 5 u = some (bA, 1) := by
  unfold dvoteOf
  refine dvote1_at_prev (by omega) ?_ okBlk_bA_view5
  show tab5 u (5 - 1) = {bA}
  rw [show (5 - 1) = 4 from rfl]
  unfold tab5
  rw [if_neg (by omega : ¬ (4:ℕ) ≤ 1), if_neg (by omega : ¬ u.val = 0), if_pos h]

/-- `v2` votes `bB` at slot 4; its decayed counted vote is `bB` at age 1. -/
theorem dvote5_v2 {u : V3} (h : u.val = 2) :
    dvoteOf view5 5 u = some (bB, 1) := by
  unfold dvoteOf
  refine dvote1_at_prev (by omega) ?_ okBlk_bB_view5
  show tab5 u (5 - 1) = {bB}
  rw [show (5 - 1) = 4 from rfl]
  unfold tab5
  rw [if_neg (by omega : ¬ (4:ℕ) ≤ 1), if_neg (by omega : ¬ u.val = 0),
    if_neg (by omega : ¬ u.val = 1), if_pos (by omega : (4:ℕ) ≤ 4)]

/-! ## The decayed weights: the tie is broken by the aged honest vote -/

/-- The decayed weight of the honest branch at the attack slot:
`w 3 + w 1` — the aged slot-2 vote plus the fresh slot-4 vote. -/
theorem dweight_bA_reorg5 (w : ℕ → ℚ) : dweight w view5 5 bA = w 3 + w 1 := by
  unfold dweight
  rw [Fin.sum_univ_three]
  rw [dvote5_v0 (u := 0) rfl, dvote5_v1 (u := 1) rfl, dvote5_v2 (u := 2) rfl]
  simp only [Option.elim_some]
  rw [if_pos (le_refl bA), if_pos (le_refl bA),
    if_neg (by decide : ¬ bA ≤ bB), add_zero]

/-- The decayed weight of the adversarial branch at the attack slot: the same
single fresh vote `w 1` the counted (windowed) fork choice sees. -/
theorem dweight_bB_reorg5 (w : ℕ → ℚ) : dweight w view5 5 bB = w 1 := by
  unfold dweight
  rw [Fin.sum_univ_three]
  rw [dvote5_v0 (u := 0) rfl, dvote5_v1 (u := 1) rfl, dvote5_v2 (u := 2) rfl]
  simp only [Option.elim_some]
  rw [if_neg (by decide : ¬ bB ≤ bA), if_neg (by decide : ¬ bB ≤ bA),
    if_pos (le_refl bB), zero_add, zero_add]

/-- **The exact-tie mechanism is broken.** The minimal hypothesis is
`0 < w 3`: strict positivity of the kernel at the age of the vote the Goldfish
window expired. No antitonicity and no positivity at any other age is used. -/
theorem dweight_lt_reorg5 {w : ℕ → ℚ} (hw3 : 0 < w 3) :
    dweight w view5 5 bB < dweight w view5 5 bA := by
  rw [dweight_bA_reorg5, dweight_bB_reorg5]
  linarith

/-- The decayed fork choice on the Theorem 5 witness view outputs the honest
`bA` at the attack slot — despite the adversarial tiebreak toward `bB` — as
soon as `0 < w 3`. -/
theorem dfc_reorg5 {w : ℕ → ℚ} (hw3 : 0 < w 3) : dfc w view5 5 = bA :=
  dfc_eq_bA okBlk_bA_view5 (by rw [view5_fst]; decide) (dweight_lt_reorg5 hw3)

/-- **Theorem 5 attack neutralized.** For *every* decay kernel `K`, the
decayed fork choice on the exact Theorem 5 witness view at the exact attack
slot outputs the honest branch `bA` — where the windowed fork choice of the
witness outputs `bB` (`fcVB_reorg5`). The reorg step of the Theorem 5
execution therefore does not go through under any decay kernel. -/
theorem theorem5_attack_neutralized (K : DecayKernel) :
    dfc K.w view5 5 = bA :=
  dfc_reorg5 (K.pos 3)

/-- The negation form: no decay kernel lets the adversarial `bB` win the
attack slot of the Theorem 5 witness. -/
theorem theorem5_attack_neutralized' (K : DecayKernel) :
    dfc K.w view5 5 ≠ bB := by
  rw [theorem5_attack_neutralized K]
  decide

end Decay

end RLMDGhost
