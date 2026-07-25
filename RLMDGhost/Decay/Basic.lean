import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import RLMDGhost.Tightness.Witness

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-!
# Decay kernels — an age-weighted fork choice without hard expiry

The tightness counterexamples of Theorems 5 and 11 defeat RLMD-GHOST through
two ingredients acting together:

1. **hard expiry** — the `η`-window of `cand` drops *all* honest votes older
   than `η` slots at once, collapsing the honest branch's weight to the single
   still-in-window vote; and
2. **an exact `1–1` tie** — the surviving honest vote and the single
   adversarial vote tie, and the adversarial tiebreak (`fcVB`, tiebreak toward
   `bB`) resolves the tie against the honest chain.

This file sets up a parallel counted-vote layer in which the hard cutoff is
replaced by a **decay kernel**: a strictly positive, antitone weight
`w : ℕ → ℚ` on the *age* of a latest message. Every latest vote is counted at
every slot — an older vote merely counts *less*, never zero. The layer mirrors
`RLMDGhost.Tightness.Witness` exactly:

* `dvote1`/`dvoteOf` — the latest-message extraction over the **whole** past
  (technically: `voteOf1` at window `η := s`, so the candidate slots are all of
  `[0, s − 1]`), returning the vote *and its age* `s − L`;
* `dweight` — the kernel-weighted vote mass of a block: the sum, over all
  validators, of `w (age)` for each counted latest vote at or below the block;
* `dfc` — GHOST on the four-block witness tree over the decayed weights, with
  the genesis-fork tiebreak **toward `bB`** — i.e. the *same adversarial
  tiebreak* as the `fcVB` used by the Theorem 5/11 witnesses. Any defense
  proved against `dfc` therefore does not smuggle the win in through a
  friendlier tiebreak: it must come from a *strict* weight inequality.

The defense files (`Decay.Theorem5Defense`, `Decay.Theorem11Defense`) show
that on the *same* witness executions the strict inequality holds for every
decay kernel, so the tie — hence the reorg — never materializes.
`Decay.Frontier` records the honest limitation: a kernel that does not
actually decay (the constant kernel) reproduces the `η = ∞` (LMD-GHOST)
counted weights exactly, and with them the Theorem 4 staleness reorg.

No file in `RLMDGhost.Tightness` is modified; this is a parallel layer.
-/

namespace RLMDGhost

namespace Decay

open Tightness Tightness.Blk

/-! ## Decay kernels -/

/-- An age-decay kernel: a weight `w a : ℚ` for a latest message of age `a`
slots. `pos` is the **no-hard-cutoff** property — a vote of *any* age retains
strictly positive weight, in contrast with the `η`-window of `FIL_η-exp`,
which zeroes every vote of age `> η` at once. `antitone` orients the kernel:
older votes never count more than newer ones (the constant kernel `w ≡ 1`,
i.e. LMD-GHOST, is the degenerate extreme point; see `Decay.Frontier`). -/
structure DecayKernel where
  /-- The weight of a latest message of age `a` slots. -/
  w : ℕ → ℚ
  /-- Strict positivity at every age: no hard cutoff. -/
  pos : ∀ a : ℕ, 0 < w a
  /-- Older votes never outweigh newer ones. -/
  antitone : ∀ ⦃a b : ℕ⦄, a ≤ b → w b ≤ w a

/-- The geometric kernel `w a = (1/2)^a`: the standard example of a strictly
positive, strictly decaying kernel. -/
def geometricKernel : DecayKernel where
  w a := (1 / 2 : ℚ) ^ a
  pos a := pow_pos (by norm_num) a
  antitone _ _ h := pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- The constant kernel `w ≡ 1`: a *legal* decay kernel that does not decay.
`Decay.Frontier` shows it reproduces the `η = ∞` (LMD-GHOST) counted fork
choice exactly — including the Theorem 4 staleness reorg. -/
def constKernel : DecayKernel where
  w _ := 1
  pos _ := one_pos
  antitone _ _ _ := le_refl 1

/-! ## The decayed latest-message extraction

The candidate-slot set with no expiry window is `cand T s s`: the window
condition `s ≤ u' + η` at `η := s` is vacuous, so the candidates are exactly
the past slots `u' < s` at which the validator's table is nonempty. All of the
`cand` bookkeeping of `Tightness.Witness` is reused verbatim. -/

/-- The decayed counted vote extracted from one validator's table at slot `s`:
at the latest past slot `L` with votes seen (no expiry window), count the vote
iff it is unique (equivocation discounting) and its target is seen — exactly
`voteOf1` at window `η := s` — and return it together with its age `s − L`. -/
noncomputable def dvote1 (K : Finset Blk) (T : Slot → Finset Blk)
    (s : ℕ) : Option (Blk × ℕ) :=
  if h : (cand T s s).Nonempty then
    if h2 : ∃ b : Blk, T ((cand T s s).max' h) = {b} ∧ okBlk K b then
      some (h2.choose, s - (cand T s s).max' h)
    else none
  else none

/-- The block component of the decayed vote is the `η = s` (full-history)
counted vote of the witness layer: `dvote1` only adds the age. -/
theorem dvote1_map_fst (K : Finset Blk) (T : Slot → Finset Blk) (s : ℕ) :
    (dvote1 K T s).map Prod.fst = voteOf1 K T s s := by
  unfold dvote1 voteOf1
  split_ifs <;> rfl

/-- Evaluation: if `L` is the maximal candidate slot and carries the single
seen vote `b`, the decayed counted vote is `b` at age `s − L`. -/
theorem dvote1_eq_some {K : Finset Blk} {T : Slot → Finset Blk} {s L : ℕ}
    {b : Blk} (hL : L ∈ cand T s s) (hmax : ∀ u' ∈ cand T s s, u' ≤ L)
    (hTb : T L = {b}) (hok : okBlk K b) :
    dvote1 K T s = some (b, s - L) := by
  have hne : (cand T s s).Nonempty := ⟨L, hL⟩
  have hLmax : (cand T s s).max' hne = L :=
    le_antisymm (hmax _ ((cand T s s).max'_mem hne)) (Finset.le_max' _ L hL)
  have hex : ∃ b : Blk, T ((cand T s s).max' hne) = {b} ∧ okBlk K b :=
    ⟨b, by rw [hLmax]; exact hTb, hok⟩
  unfold dvote1
  rw [dif_pos hne, dif_pos hex]
  have h' : T L = {hex.choose} := hLmax ▸ hex.choose_spec.1
  rw [Finset.singleton_injective (h'.symm.trans hTb), hLmax]

/-- Latest-message evaluation at the previous slot: a validator whose
slot-`(s − 1)` votes are the single seen block `b` contributes `b` at age 1
(the previous slot is automatically the latest candidate). -/
theorem dvote1_at_prev {K : Finset Blk} {T : Slot → Finset Blk} {s : ℕ}
    {b : Blk} (hs : 1 ≤ s) (hT : T (s - 1) = {b}) (hok : okBlk K b) :
    dvote1 K T s = some (b, 1) := by
  have hL : s - 1 ∈ cand T s s := by
    rw [mem_cand]
    refine ⟨by omega, by omega, ?_⟩
    rw [hT]
    exact Finset.singleton_ne_empty b
  have hmax : ∀ u' ∈ cand T s s, u' ≤ s - 1 := by
    intro u' hu'
    rw [mem_cand] at hu'
    omega
  have h := dvote1_eq_some hL hmax hT hok
  rw [h, show s - (s - 1) = 1 by omega]

/-- The decayed counted vote (with age) of validator `u` in view `W` at slot
`s`. -/
noncomputable def dvoteOf {V : Type*} (W : Vw V) (s : ℕ) (u : V) :
    Option (Blk × ℕ) :=
  dvote1 W.1 (W.2 u) s

/-! ## Decayed weights and the decayed fork choice -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The decayed weight of block `X` in view `W` at slot `s` under the age
weighting `w`: every validator whose counted latest vote targets `X` or a
descendant contributes `w (age)`; discounted validators contribute nothing.
Stated over a bare `w : ℕ → ℚ` so that each defense theorem can name the
minimal positivity hypothesis it actually uses; `DecayKernel` supplies `pos`
for the packaged statements. -/
noncomputable def dweight (w : ℕ → ℚ) (W : Vw V) (s : ℕ) (X : Blk) : ℚ :=
  ∑ u : V, ((dvoteOf W s u).elim 0 fun p => if X ≤ p.1 then w p.2 else 0)

open Classical in
/-- GHOST on the four-block witness tree over the *decayed* weights, with the
genesis-fork tiebreak **toward `bB`** — the same adversarial tiebreak as the
`fcVB` used by the Theorem 5/11 witness executions: `bB` wins unless *strictly*
outweighed by `bA`. A defense proved against `dfc` therefore cannot come from
a friendlier tiebreak; it must exhibit a strict weight inequality. -/
noncomputable def dfc (w : ℕ → ℚ) (W : Vw V) (s : ℕ) : Blk :=
  if okBlk W.1 bB ∧
      ¬(dweight w W s bB < dweight w W s bA ∧ okBlk W.1 bA) then bB
  else if okBlk W.1 bA then (if okBlk W.1 bC then bC else bA) else gen

/-- The generic defense step: if the honest branch `bA` is seen and *strictly*
outweighs `bB` in decayed weight, and `bC` is unseen, the decayed fork choice
outputs `bA` — even with the adversarial tiebreak toward `bB`. -/
theorem dfc_eq_bA {w : ℕ → ℚ} {W : Vw V} {s : ℕ}
    (hA : okBlk W.1 bA) (hC : ¬okBlk W.1 bC)
    (hlt : dweight w W s bB < dweight w W s bA) :
    dfc w W s = bA := by
  have hcond : ¬(okBlk W.1 bB ∧
      ¬(dweight w W s bB < dweight w W s bA ∧ okBlk W.1 bA)) := by
    rintro ⟨-, hno⟩
    exact hno ⟨hlt, hA⟩
  unfold dfc
  rw [if_neg hcond, if_pos hA, if_neg hC]

end Decay

end RLMDGhost
