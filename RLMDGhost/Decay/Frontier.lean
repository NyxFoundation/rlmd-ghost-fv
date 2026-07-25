import RLMDGhost.Decay.Basic
import RLMDGhost.Tightness.Theorem11
import RLMDGhost.Tightness.Theorem4

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

/-!
# The frontier: decay moves the tradeoff, it does not abolish it

The defense files show that *any* strictly positive kernel neutralizes the
exact-tie reorgs of Theorems 5 and 11 on their witness executions. This file
records the honest limitation on the other side of the frontier:

**strictly positive forever ⇒ never fully forgotten**, which is precisely the
mechanism of the Theorem 4 (`η = ∞`, LMD-GHOST) staleness attack: votes of
long-asleep validators keep counting and, combined with a single corruption,
flip the fork-choice majority. A decay kernel does not escape this dichotomy
for free — it only trades the *hard* expiry cliff for a *quantitative* one:

* if the kernel does not decay at all (the constant kernel `w ≡ 1`), the
  decayed layer *is* the `η = ∞` counted layer. We prove this exactly:
  `dweight_const_eq` identifies the constant-kernel decayed weight with the
  full-history counted weight of the witness layer, `dfc_const_eq_fcVB`
  identifies the constant-kernel decayed fork choice with the `η = s` counted
  fork choice (same adversarial tiebreak) on *every* view, and
  `constKernel_reorg4` re-runs the Theorem 4 reorg verbatim through the
  decayed layer: on `view4 τ` at the attack slot `τ + 4` the constant-kernel
  decayed fork choice outputs the adversarial `bB` (stale weight
  `4 = w·4 > 3 = w·3`);
* if the kernel does decay, the Theorem 4 mechanism is not eliminated but
  *repriced*: on `view4 τ` the stale `bB` mass is
  `w (τ + 2) + w (τ + 2) + w 1 + w 1` (two sleepers aged `τ + 2`, two fresh
  adversarial votes) against honest `3 · w 1`, so the reorg goes through
  exactly when `2 · w (τ + 2) > w 1` — a fast-enough decay
  (e.g. geometric, for large `τ`) defeats it, a slow one does not. We prove
  the boundary statement `dweight_reorg4`/`constKernel` side here and leave
  the quantitative kernel-vs-`τ` analysis, together with a full security
  theorem for the decayed protocol (a Theorem 8 analogue with a
  kernel-dependent safety margin), as future work — it needs the general
  protocol layer, not the four-block witness.

So the scientific claim formalized in this directory is deliberately modest:
the decay kernel removes the *tie-at-the-cliff* attack vector of the hard
window (Theorems 5/11) on their witnesses, while degenerating to the known
LMD-GHOST staleness regime (Theorem 4) when it does not actually decay.
-/

namespace RLMDGhost

namespace Decay

open Tightness Tightness.Blk

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- One validator's contribution under the constant kernel is the indicator of
its full-history (`η = s`) counted vote lying at or below `X`. -/
private theorem dvote1_const_term (K : Finset Blk) (T : Slot → Finset Blk)
    (s : ℕ) (X : Blk) :
    ((dvote1 K T s).elim 0 fun p => if X ≤ p.1 then (1 : ℚ) else 0) =
      if ∃ b, voteOf1 K T s s = some b ∧ X ≤ b then (1 : ℚ) else 0 := by
  have hmap := dvote1_map_fst K T s
  rcases hd : dvote1 K T s with - | ⟨b, a⟩ <;> rw [hd] at hmap
  · have hv : voteOf1 K T s s = none := hmap.symm
    rw [hv]
    simp
  · have hv : voteOf1 K T s s = some b := hmap.symm
    simp only [Option.elim_some]
    by_cases hX : X ≤ b
    · rw [if_pos hX, if_pos ⟨b, hv, hX⟩]
    · rw [if_neg hX, if_neg]
      rintro ⟨b', hb', hXb'⟩
      rw [hv] at hb'
      obtain rfl := Option.some.inj hb'
      exact hX hXb'

open Classical in
/-- **Constant kernel = `η = ∞` counted weight.** With `w ≡ 1` the decayed
weight of every block in every view is exactly the full-history counted weight
of the witness layer — the `η = s` window `fcV`/`fcVB` weight, i.e. the
LMD-GHOST regime of Theorem 4. -/
theorem dweight_const_eq (W : Vw V) (s : ℕ) (X : Blk) :
    dweight (fun _ => 1) W s X = (weight X (votesV W s s) : ℚ) := by
  classical
  rw [weight_votesV_eq, Finset.card_filter]
  push_cast
  unfold dweight
  refine Finset.sum_congr rfl fun u _ => ?_
  exact dvote1_const_term W.1 (W.2 u) s X

/-- **Constant kernel = LMD-GHOST fork choice.** With `w ≡ 1` the decayed fork
choice coincides, on every view and slot, with the full-history (`η = s`,
i.e. `η = ∞` at every evaluated slot) counted fork choice with the same
adversarial tiebreak — `fcVB` in the Theorem 4 regime. The decayed layer is a
strict generalization: it ties back to the existing witness layer at the
non-decaying extreme point. -/
theorem dfc_const_eq_fcVB (W : Vw V) (s : ℕ) :
    dfc (fun _ => 1) W s = fcVB W s s := by
  have key : (dweight (fun _ => 1) W s bB < dweight (fun _ => 1) W s bA) ↔
      (weight bB (votesV W s s) < weight bA (votesV W s s)) := by
    rw [dweight_const_eq, dweight_const_eq, Nat.cast_lt]
  unfold dfc fcVB
  by_cases hc : okBlk W.1 bB ∧
      ¬(weight bB (votesV W s s) < weight bA (votesV W s s) ∧ okBlk W.1 bA)
  · rw [if_pos hc, if_pos ⟨hc.1, fun h => hc.2 ⟨key.mp h.1, h.2⟩⟩]
  · rw [if_neg hc, if_neg fun h => hc ⟨h.1, fun h2 => h.2 ⟨key.mpr h2.1, h2.2⟩⟩]

/-- **The Theorem 4 staleness reorg survives a non-decaying kernel.** On the
Theorem 4 witness view, at its attack slot `τ + 4`, the constant-kernel
decayed fork choice outputs the adversarial `bB`: the never-decayed votes of
the two long-asleep validators plus the two adversarial votes (`weight 4`)
outweigh the three honest votes (`weight 3`), exactly as in `fcV_reorg4`. A
positivity-only kernel therefore does *not* dominate hard expiry everywhere:
`pos` alone reintroduces the `η = ∞` staleness risk, and an actual quantitative
decay bound is needed to escape the Theorem 4 regime. -/
theorem constKernel_reorg4 (τ : ℕ) :
    dfc constKernel.w (view4 τ) (τ + 4) = bB := by
  show dfc (fun _ => 1) (view4 τ) (τ + 4) = bB
  unfold dfc
  rw [if_pos]
  refine ⟨okBlk_bB_view4 τ, ?_⟩
  rintro ⟨hlt, -⟩
  rw [dweight_const_eq, dweight_const_eq, weight_bA_reorg4, weight_bB_reorg4]
    at hlt
  norm_num at hlt

end Decay

end RLMDGhost
