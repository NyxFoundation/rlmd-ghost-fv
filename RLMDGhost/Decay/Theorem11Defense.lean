import RLMDGhost.Decay.Basic
import RLMDGhost.Tightness.Theorem11

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

/-!
# Decay defense against the Theorem 11 witness

The Theorem 11 (general `η ≥ 2`) attack lands on the *same* view `view11 η`
used here: at the reorg slot `η + 3` the length-`η` tpa has pushed `v0`'s
slot-2 vote for the honest `bA` out of the window `[3, η + 2]`, leaving a
`1–1` tie (`weight_bA_reorg11`, `weight_bB_reorg11`) that the adversarial
tiebreak resolves to `bB` (`fcVB_reorg11`).

Under a decay kernel there is no window: `v0`'s slot-2 vote is still counted,
aged `η + 1`. The decayed latest votes at slot `η + 3` are

* `v0 ↦ (bA, age η + 1)` — the vote the `η`-window expired,
* `v1 ↦ (bA, age 1)`,
* `v2 ↦ (bB, age 1)`,

so `dweight w bA = w (η + 1) + w 1` strictly exceeds `dweight w bB = w 1` as
soon as `w (η + 1) > 0` — the **minimal hypothesis**: strict positivity of the
kernel at the expired vote's age (one slot past the window length). Neither
antitonicity nor positivity at any other age is needed, nor even `η ≥ 2` (the
vote-table computations hold for every `η`); the witness needs `η ≥ 2` only
for its sleepiness bookkeeping, not for the weights. The surplus holds *with
the adversarial tiebreak toward `bB` still in force* (`dfc` mirrors `fcVB`),
so for every `DecayKernel` the decayed fork choice outputs `bA` at the attack
slot and the reorg step `fcVB (view11 η) η (η + 3) = bB` of the Theorem 11
witness does not go through (`theorem11_attack_neutralized`).
-/

namespace RLMDGhost

namespace Decay

open Tightness Tightness.Blk

/-! ## The decayed latest votes on `view11 η` at the attack slot `η + 3` -/

/-- `v0`'s slot-2 `bA` vote — hard-expired by the `η`-window — is counted by
the decayed extraction, at age `(η + 3) − 2 = η + 1`. -/
theorem dvote11_v0 {η : ℕ} {u : V3} (h : u.val = 0) :
    dvoteOf (view11 η) (η + 3) u = some (bA, η + 1) := by
  unfold dvoteOf
  show dvote1 (view11 η).1 (tab11 η u) (η + 3) = some (bA, η + 1)
  have hT2 : tab11 η u 2 = {bA} := by
    unfold tab11
    rw [if_neg (by omega : ¬ (2:ℕ) ≤ 1), if_pos h, if_pos rfl]
  have hL : (2:ℕ) ∈ cand (tab11 η u) (η + 3) (η + 3) := by
    rw [mem_cand]
    refine ⟨by omega, by omega, ?_⟩
    rw [hT2]
    exact Finset.singleton_ne_empty bA
  have hmax : ∀ u' ∈ cand (tab11 η u) (η + 3) (η + 3), u' ≤ 2 := by
    intro u' hu'
    rw [mem_cand] at hu'
    obtain ⟨hlt, -, hne⟩ := hu'
    by_contra hgt
    apply hne
    show tab11 η u u' = ∅
    unfold tab11
    rw [if_neg (by omega : ¬ u' ≤ 1), if_pos h, if_neg (by omega : ¬ u' = 2)]
  have h11 := dvote1_eq_some (K := (view11 η).1) hL hmax hT2 (okBlk_bA_view11 η)
  rw [h11, show η + 3 - 2 = η + 1 by omega]

/-- `v1` votes `bA` at slot `η + 2`; its decayed counted vote is `bA` at
age 1. -/
theorem dvote11_v1 {η : ℕ} {u : V3} (h : u.val = 1) :
    dvoteOf (view11 η) (η + 3) u = some (bA, 1) := by
  unfold dvoteOf
  refine dvote1_at_prev (by omega) ?_ (okBlk_bA_view11 η)
  show tab11 η u (η + 3 - 1) = {bA}
  rw [show η + 3 - 1 = η + 2 by omega]
  unfold tab11
  rw [if_neg (by omega : ¬ η + 2 ≤ 1), if_neg (by omega : ¬ u.val = 0), if_pos h]

/-- `v2` votes `bB` at slot `η + 2`; its decayed counted vote is `bB` at
age 1. -/
theorem dvote11_v2 {η : ℕ} {u : V3} (h : u.val = 2) :
    dvoteOf (view11 η) (η + 3) u = some (bB, 1) := by
  unfold dvoteOf
  refine dvote1_at_prev (by omega) ?_ (okBlk_bB_view11 η)
  show tab11 η u (η + 3 - 1) = {bB}
  rw [show η + 3 - 1 = η + 2 by omega]
  unfold tab11
  rw [if_neg (by omega : ¬ η + 2 ≤ 1), if_neg (by omega : ¬ u.val = 0),
    if_neg (by omega : ¬ u.val = 1), if_pos (by omega : 2 + η ≤ η + 2)]

/-! ## The decayed weights: the tie is broken by the aged honest vote -/

/-- The decayed weight of the honest branch at the attack slot:
`w (η + 1) + w 1` — the aged slot-2 vote plus the fresh slot-`(η + 2)`
vote. -/
theorem dweight_bA_reorg11 (η : ℕ) (w : ℕ → ℚ) :
    dweight w (view11 η) (η + 3) bA = w (η + 1) + w 1 := by
  unfold dweight
  rw [Fin.sum_univ_three]
  rw [dvote11_v0 (u := 0) rfl, dvote11_v1 (u := 1) rfl, dvote11_v2 (u := 2) rfl]
  simp only [Option.elim_some]
  rw [if_pos (le_refl bA), if_pos (le_refl bA),
    if_neg (by decide : ¬ bA ≤ bB), add_zero]

/-- The decayed weight of the adversarial branch at the attack slot: the same
single fresh vote `w 1` the windowed fork choice sees. -/
theorem dweight_bB_reorg11 (η : ℕ) (w : ℕ → ℚ) :
    dweight w (view11 η) (η + 3) bB = w 1 := by
  unfold dweight
  rw [Fin.sum_univ_three]
  rw [dvote11_v0 (u := 0) rfl, dvote11_v1 (u := 1) rfl, dvote11_v2 (u := 2) rfl]
  simp only [Option.elim_some]
  rw [if_neg (by decide : ¬ bB ≤ bA), if_neg (by decide : ¬ bB ≤ bA),
    if_pos (le_refl bB), zero_add, zero_add]

/-- **The exact-tie mechanism is broken.** The minimal hypothesis is
`0 < w (η + 1)`: strict positivity of the kernel at the age of the vote the
`η`-window expired. No antitonicity, no positivity at any other age, and no
`η ≥ 2` is used. -/
theorem dweight_lt_reorg11 {η : ℕ} {w : ℕ → ℚ} (hw : 0 < w (η + 1)) :
    dweight w (view11 η) (η + 3) bB < dweight w (view11 η) (η + 3) bA := by
  rw [dweight_bA_reorg11, dweight_bB_reorg11]
  linarith

/-- The decayed fork choice on the Theorem 11 witness view outputs the honest
`bA` at the attack slot — despite the adversarial tiebreak toward `bB` — as
soon as `0 < w (η + 1)`. -/
theorem dfc_reorg11 {η : ℕ} {w : ℕ → ℚ} (hw : 0 < w (η + 1)) :
    dfc w (view11 η) (η + 3) = bA :=
  dfc_eq_bA (okBlk_bA_view11 η) (by rw [view11_fst]; decide)
    (dweight_lt_reorg11 hw)

/-- **Theorem 11 attack neutralized.** For every `η` and *every* decay kernel
`K`, the decayed fork choice on the exact Theorem 11 witness view at the exact
attack slot `η + 3` outputs the honest branch `bA` — where the windowed fork
choice of the witness outputs `bB` (`fcVB_reorg11`, for `η ≥ 2`). The reorg
step of the Theorem 11 execution therefore does not go through under any decay
kernel. -/
theorem theorem11_attack_neutralized (η : ℕ) (K : DecayKernel) :
    dfc K.w (view11 η) (η + 3) = bA :=
  dfc_reorg11 (K.pos (η + 1))

/-- The negation form: no decay kernel lets the adversarial `bB` win the
attack slot of the Theorem 11 witness. -/
theorem theorem11_attack_neutralized' (η : ℕ) (K : DecayKernel) :
    dfc K.w (view11 η) (η + 3) ≠ bB := by
  rw [theorem11_attack_neutralized η K]
  decide

end Decay

end RLMDGhost
