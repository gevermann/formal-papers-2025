module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.ClosableForms
public import Papers.arxiv_2510_15546.Forms

import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
import TauCeti.Analysis.Normed.Operator.Completion

/-!
# Total and Block Friedrichs Realizations and Orthogonal Direct Sum

Formalizes the second half of Section 4.2 (`prop:friedrichs` and `cor:3-1-friedrichs`) of Ennaceur
and Jadlaoui (`arXiv:2510.15546`):

1. **Total Friedrichs realization (`prop:friedrichs`)**: `hodgeTotalFormSpace`,
   `hodgeTotalFormEmbed`, `hodgeTotalClosedForm`, `hodgeTotalFriedrichs`, half-power domain and
   form representation (`mem_rpow_half_hodgeTotalFriedrichs_domain_iff`,
   `inner_rpow_half_hodgeTotalFriedrichs`), uniqueness (`eq_hodgeTotalFriedrichs_of_rpow_half`),
   and identification with `(hodgeTotalOp S hlf).friedrichsExtension` under local finiteness
   (`friedrichsExtension_hodgeTotalOp_eq`).
2. **Block realizations and orthogonal direct sum (`cor:3-1-friedrichs`)**: `downBlockFormSpace`,
   `upBlockFormSpace`, `hodgeBlockFormSpace`, `downBlockFriedrichs`, `upBlockFriedrichs`,
   `hodgeBlockFriedrichs`, `hodgeBlockSemigroup`, their half-power and Friedrichs extension
   characterizations, and the coordinatewise orthogonal direct sum
   `hodgeTotalFriedrichs = ⨁_k hodgeBlockFriedrichs` (`mem_range_hodgeTotalFormEmbed_iff`,
   `hodgeTotalFriedrichs_domain_iff`, `hodgeTotalFriedrichs_apply_coord`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2510_15546

/-! ### 1. Total Friedrichs realization (`prop:friedrichs`) -/

section TotalFriedrichs

variable {V : Type*} {n : ℕ}

/-- Form-closure Hilbert space `D[\mathfrak{q}]` for the total Hodge form (`prop:friedrichs`). -/
abbrev hodgeTotalFormSpace (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees) : Type _ :=
  FormSpace (hodgeTotalForm S hdeg) (hodgeTotalForm_conj_symm S hdeg) (hodgeTotalForm_nonneg S hdeg)

/-- Canonical embedding `D[\mathfrak{q}] →L[ℂ] TotalWeightedCochain S`. -/
@[expose] def hodgeTotalFormEmbed (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees) :
    hodgeTotalFormSpace S hdeg →L[ℂ] TotalWeightedCochain S :=
  formEmbed (hodgeTotalForm S hdeg) (hodgeTotalForm_conj_symm S hdeg) (hodgeTotalForm_nonneg S hdeg)

theorem hodgeTotalFormEmbed_def (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees) :
    hodgeTotalFormEmbed S hdeg = formEmbed (hodgeTotalForm S hdeg)
      (hodgeTotalForm_conj_symm S hdeg) (hodgeTotalForm_nonneg S hdeg) := by rfl

@[simp] theorem hodgeTotalFormEmbed_apply (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (x : hodgeTotalFormSpace S hdeg) :
    hodgeTotalFormEmbed S hdeg x = formEmbed (hodgeTotalForm S hdeg)
      (hodgeTotalForm_conj_symm S hdeg) (hodgeTotalForm_nonneg S hdeg) x := by rfl

/-- Closed total Hodge sesquilinear form `\mathfrak{q}` on `hodgeTotalFormSpace S hdeg`. -/
@[expose] def hodgeTotalClosedForm (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees) :
    hodgeTotalFormSpace S hdeg →L⋆[ℂ] hodgeTotalFormSpace S hdeg →L[ℂ] ℂ :=
  closedForm (hodgeTotalForm S hdeg) (hodgeTotalForm_conj_symm S hdeg)
    (hodgeTotalForm_nonneg S hdeg)

theorem hodgeTotalClosedForm_def (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees) :
    hodgeTotalClosedForm S hdeg = closedForm (hodgeTotalForm S hdeg)
      (hodgeTotalForm_conj_symm S hdeg) (hodgeTotalForm_nonneg S hdeg) := by rfl

@[simp] theorem hodgeTotalClosedForm_apply (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (x y : hodgeTotalFormSpace S hdeg) :
    hodgeTotalClosedForm S hdeg x y = closedForm (hodgeTotalForm S hdeg)
      (hodgeTotalForm_conj_symm S hdeg) (hodgeTotalForm_nonneg S hdeg) x y := by rfl

/-- **Proposition (`prop:friedrichs`)**: total Friedrichs realization `L^{\mathrm{F}}`. -/
@[expose] def hodgeTotalFriedrichs (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees) :
    TotalWeightedCochain S →ₗ.[ℂ] TotalWeightedCochain S :=
  closableFormOp (hodgeTotalForm S hdeg) (hodgeTotalForm_conj_symm S hdeg)
    (hodgeTotalForm_nonneg S hdeg) (dense_compactTotalCore S)
    (fun _ hf0 hfq ↦ hodgeTotalForm_closable S hdeg hf0 hfq)

theorem hodgeTotalFriedrichs_def (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees) :
    hodgeTotalFriedrichs S hdeg = closableFormOp (hodgeTotalForm S hdeg)
      (hodgeTotalForm_conj_symm S hdeg) (hodgeTotalForm_nonneg S hdeg)
      (dense_compactTotalCore S) (fun _ hf0 hfq ↦ hodgeTotalForm_closable S hdeg hf0 hfq) := by rfl

theorem isSelfAdjoint_hodgeTotalFriedrichs (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) : IsSelfAdjoint (hodgeTotalFriedrichs S hdeg) :=
  isSelfAdjoint_closableFormOp (hodgeTotalForm S hdeg) (hodgeTotalForm_conj_symm S hdeg)
    (hodgeTotalForm_nonneg S hdeg) (dense_compactTotalCore S)
    (fun _ hf0 hfq ↦ hodgeTotalForm_closable S hdeg hf0 hfq)

theorem isNonnegative_hodgeTotalFriedrichs (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) : (hodgeTotalFriedrichs S hdeg).IsNonnegative :=
  isNonnegative_closableFormOp (hodgeTotalForm S hdeg) (hodgeTotalForm_conj_symm S hdeg)
    (hodgeTotalForm_nonneg S hdeg) (dense_compactTotalCore S)
    (fun _ hf0 hfq ↦ hodgeTotalForm_closable S hdeg hf0 hfq)

theorem dense_hodgeTotalFriedrichs_domain (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) :
    Dense ((hodgeTotalFriedrichs S hdeg).domain : Set (TotalWeightedCochain S)) :=
  dense_closableFormOp_domain (hodgeTotalForm S hdeg) (hodgeTotalForm_conj_symm S hdeg)
    (hodgeTotalForm_nonneg S hdeg) (dense_compactTotalCore S)
    (fun _ hf0 hfq ↦ hodgeTotalForm_closable S hdeg hf0 hfq)

theorem mem_rpow_half_hodgeTotalFriedrichs_domain_iff (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (u : TotalWeightedCochain S) :
    u ∈ ((hodgeTotalFriedrichs S hdeg).rpow (isSelfAdjoint_hodgeTotalFriedrichs S hdeg)
        (isNonnegative_hodgeTotalFriedrichs S hdeg) (1 / 2)).domain ↔
      u ∈ Set.range (hodgeTotalFormEmbed S hdeg) :=
  mem_rpow_half_closableFormOp_domain_iff (hodgeTotalForm S hdeg)
    (hodgeTotalForm_conj_symm S hdeg) (hodgeTotalForm_nonneg S hdeg) (dense_compactTotalCore S)
    (fun _ hf0 hfq ↦ hodgeTotalForm_closable S hdeg hf0 hfq) u

theorem inner_rpow_half_hodgeTotalFriedrichs (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (x y : hodgeTotalFormSpace S hdeg) :
    let L := hodgeTotalFriedrichs S hdeg
    let hL := isSelfAdjoint_hodgeTotalFriedrichs S hdeg
    let hL_nn := isNonnegative_hodgeTotalFriedrichs S hdeg
    have hx : hodgeTotalFormEmbed S hdeg x ∈ (L.rpow hL hL_nn (1 / 2)).domain :=
      (mem_rpow_half_hodgeTotalFriedrichs_domain_iff S hdeg _).mpr ⟨x, rfl⟩
    have hy : hodgeTotalFormEmbed S hdeg y ∈ (L.rpow hL hL_nn (1 / 2)).domain :=
      (mem_rpow_half_hodgeTotalFriedrichs_domain_iff S hdeg _).mpr ⟨y, rfl⟩
    ⟪L.rpow hL hL_nn (1 / 2) ⟨hodgeTotalFormEmbed S hdeg x, hx⟩,
      L.rpow hL hL_nn (1 / 2) ⟨hodgeTotalFormEmbed S hdeg y, hy⟩⟫_ℂ =
      hodgeTotalClosedForm S hdeg x y :=
  inner_rpow_half_closableFormOp (hodgeTotalForm S hdeg) (hodgeTotalForm_conj_symm S hdeg)
    (hodgeTotalForm_nonneg S hdeg) (dense_compactTotalCore S)
    (fun _ hf0 hfq ↦ hodgeTotalForm_closable S hdeg hf0 hfq) x y

/-- Uniqueness part of **Proposition (`prop:friedrichs`)**. -/
theorem eq_hodgeTotalFriedrichs_of_rpow_half (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) {L : TotalWeightedCochain S →ₗ.[ℂ] TotalWeightedCochain S}
    (hL : IsSelfAdjoint L) (hL_nn : L.IsNonnegative)
    (hdom : (L.rpow hL hL_nn (1 / 2)).domain = Set.range (hodgeTotalFormEmbed S hdeg))
    (hnorm : ∀ x : hodgeTotalFormSpace S hdeg,
      ‖L.rpow hL hL_nn (1 / 2)
        ⟨hodgeTotalFormEmbed S hdeg x,
          (Set.ext_iff.mp hdom (hodgeTotalFormEmbed S hdeg x)).mpr ⟨x, rfl⟩⟩‖ ^ 2 =
        (hodgeTotalClosedForm S hdeg x x).re) :
    L = hodgeTotalFriedrichs S hdeg :=
  eq_closableFormOp_of_rpow_half (hodgeTotalForm S hdeg) (hodgeTotalForm_conj_symm S hdeg)
    (hodgeTotalForm_nonneg S hdeg) (dense_compactTotalCore S)
    (fun _ hf0 hfq ↦ hodgeTotalForm_closable S hdeg hf0 hfq) hL hL_nn hdom hnorm

theorem inner_downBlockOp_eq_form (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) (u v : compactSkewCore S k hk) :
    ⟪(u : WeightedL2Cochain S k hk), downBlockOp S k hk hlf ⟨v.1, v.2⟩⟫_ℂ =
      downBlockForm S k hk u v := by
  cases k with
  | zero =>
    rw [downBlockOp_apply, downBlockCoreLM_zero, LinearMap.zero_apply, downBlockForm_zero,
      LinearMap.zero_apply, LinearMap.zero_apply, inner_zero_right]
  | succ k' =>
    rw [downBlockOp_apply, downBlockCoreLM_succ_apply, downBlockForm_succ_apply,
      ← inner_conj_symm u.1,
      inner_coboundaryWeighted_eq_codiffWeighted hk hlf.hasFiniteUpDegrees _ u.2,
      inner_conj_symm]

theorem inner_upBlockOp_eq_form (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) (u v : compactSkewCore S k hk) :
    ⟪(u : WeightedL2Cochain S k hk), upBlockOp S k hk hlf ⟨v.1, v.2⟩⟫_ℂ =
      upBlockForm S k hk hlf.hasFiniteUpDegrees u v := by
  rw [upBlockOp_apply, upBlockCoreLM_apply, upBlockForm_apply]
  by_cases hlt : k < n
  · simp only [hlt, ↓reduceDIte]
    exact (inner_coboundaryWeighted_eq_codiffWeighted hlt hlf.hasFiniteUpDegrees u.2 _).symm
  · simp only [hlt, ↓reduceDIte, inner_zero_right]

theorem inner_hodgeBlockOp_eq_form (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) (u v : compactSkewCore S k hk) :
    ⟪(u : WeightedL2Cochain S k hk), hodgeBlockOp S k hk hlf ⟨v.1, v.2⟩⟫_ℂ =
      hodgeBlockForm S k hk hlf.hasFiniteUpDegrees u v := by
  rw [hodgeBlockOp_apply, inner_add_right, inner_downBlockOp_eq_form, inner_upBlockOp_eq_form,
    hodgeBlockForm_apply, add_comm]

theorem inner_hodgeTotalOp_eq_form (S : WeightedFlagComplex V n) (hlf : S.graph.IsLocallyFinite)
    (u v : compactTotalCore S) :
    ⟪(u : TotalWeightedCochain S), hodgeTotalOp S hlf ⟨v.1, v.2⟩⟫_ℂ =
      hodgeTotalForm S hlf.hasFiniteUpDegrees u v := by
  rw [PiLp.inner_apply, hodgeTotalForm_eq_sum_hodgeBlockForm]
  exact Finset.sum_congr rfl fun k _ ↦
    inner_hodgeBlockOp_eq_form S k.1 (Nat.le_of_lt_succ k.2) hlf ⟨u.1 k, u.2 k⟩ ⟨v.1 k, v.2 k⟩

/-- Under local finiteness, `hodgeTotalFriedrichs` coincides with the Friedrichs extension of
`hodgeTotalOp` (**Proposition (`prop:friedrichs`)**). -/
theorem friedrichsExtension_hodgeTotalOp_eq (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite) :
    (hodgeTotalOp S hlf).friedrichsExtension (hodgeTotalOp_isFormalAdjoint S hlf)
        (hodgeTotalOp_isNonnegative S hlf) =
      hodgeTotalFriedrichs S hlf.hasFiniteUpDegrees :=
  friedrichsExtension_eq_closableFormOp (hodgeTotalForm S hlf.hasFiniteUpDegrees)
    (hodgeTotalForm_conj_symm S hlf.hasFiniteUpDegrees)
    (hodgeTotalForm_nonneg S hlf.hasFiniteUpDegrees) (dense_compactTotalCore S)
    (fun _ hf0 hfq ↦ hodgeTotalForm_closable S hlf.hasFiniteUpDegrees hf0 hfq)
    (T := hodgeTotalOp S hlf) rfl (inner_hodgeTotalOp_eq_form S hlf)

end TotalFriedrichs

/-! ### 2. Block realizations and orthogonal direct sum (`cor:3-1-friedrichs`) -/

section BlockFriedrichs

variable {V : Type*} {n : ℕ}

/-- Form-closure Hilbert space `D[\mathfrak{q}_k^-]` for the down-Laplacian block. -/
abbrev downBlockFormSpace (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) : Type _ :=
  FormSpace (downBlockForm S k hk) (downBlockForm_conj_symm S k hk)
    (fun u ↦ (downBlockForm_nonneg S k hk u).1)

/-- Form-closure Hilbert space `D[\mathfrak{q}_k^+]` for the up-Laplacian block. -/
abbrev upBlockFormSpace (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : Type _ :=
  FormSpace (upBlockForm S k hk hdeg) (upBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1)

/-- Form-closure Hilbert space `D[\mathfrak{q}_k]` for the degree-`k` Hodge block. -/
abbrev hodgeBlockFormSpace (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : Type _ :=
  FormSpace (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1)

/-- Canonical embedding `D[\mathfrak{q}_k^-] →L[ℂ] WeightedL2Cochain S k hk`. -/
@[expose] def downBlockFormEmbed (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    downBlockFormSpace S k hk →L[ℂ] WeightedL2Cochain S k hk :=
  formEmbed (downBlockForm S k hk) (downBlockForm_conj_symm S k hk)
    (fun u ↦ (downBlockForm_nonneg S k hk u).1)

/-- Canonical embedding `D[\mathfrak{q}_k^+] →L[ℂ] WeightedL2Cochain S k hk`. -/
@[expose] def upBlockFormEmbed (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    upBlockFormSpace S k hk hdeg →L[ℂ] WeightedL2Cochain S k hk :=
  formEmbed (upBlockForm S k hk hdeg) (upBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1)

/-- Canonical embedding `D[\mathfrak{q}_k] →L[ℂ] WeightedL2Cochain S k hk`. -/
@[expose] def hodgeBlockFormEmbed (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    hodgeBlockFormSpace S k hk hdeg →L[ℂ] WeightedL2Cochain S k hk :=
  formEmbed (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1)

/-- Closed down-Laplacian form `\mathfrak{q}_k^-`. -/
@[expose] def downBlockClosedForm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    downBlockFormSpace S k hk →L⋆[ℂ] downBlockFormSpace S k hk →L[ℂ] ℂ :=
  closedForm (downBlockForm S k hk) (downBlockForm_conj_symm S k hk)
    (fun u ↦ (downBlockForm_nonneg S k hk u).1)

/-- Closed up-Laplacian form `\mathfrak{q}_k^+`. -/
@[expose] def upBlockClosedForm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    upBlockFormSpace S k hk hdeg →L⋆[ℂ] upBlockFormSpace S k hk hdeg →L[ℂ] ℂ :=
  closedForm (upBlockForm S k hk hdeg) (upBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1)

/-- Closed degree-`k` Hodge form `\mathfrak{q}_k`. -/
@[expose] def hodgeBlockClosedForm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    hodgeBlockFormSpace S k hk hdeg →L⋆[ℂ] hodgeBlockFormSpace S k hk hdeg →L[ℂ] ℂ :=
  closedForm (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1)

theorem downBlockFormEmbed_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    downBlockFormEmbed S k hk = formEmbed (downBlockForm S k hk) (downBlockForm_conj_symm S k hk)
      (fun u ↦ (downBlockForm_nonneg S k hk u).1) := by rfl

@[simp] theorem downBlockFormEmbed_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (x : downBlockFormSpace S k hk) :
    downBlockFormEmbed S k hk x = formEmbed (downBlockForm S k hk)
      (downBlockForm_conj_symm S k hk) (fun u ↦ (downBlockForm_nonneg S k hk u).1) x := by rfl

theorem upBlockFormEmbed_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    upBlockFormEmbed S k hk hdeg = formEmbed (upBlockForm S k hk hdeg)
      (upBlockForm_conj_symm S k hk hdeg) (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1) := by rfl

@[simp] theorem upBlockFormEmbed_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (x : upBlockFormSpace S k hk hdeg) :
    upBlockFormEmbed S k hk hdeg x = formEmbed (upBlockForm S k hk hdeg)
      (upBlockForm_conj_symm S k hk hdeg)
      (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1) x := by rfl

theorem hodgeBlockFormEmbed_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    hodgeBlockFormEmbed S k hk hdeg = formEmbed (hodgeBlockForm S k hk hdeg)
      (hodgeBlockForm_conj_symm S k hk hdeg)
      (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1) := by rfl

@[simp] theorem hodgeBlockFormEmbed_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (x : hodgeBlockFormSpace S k hk hdeg) :
    hodgeBlockFormEmbed S k hk hdeg x = formEmbed (hodgeBlockForm S k hk hdeg)
      (hodgeBlockForm_conj_symm S k hk hdeg)
      (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1) x := by rfl

theorem downBlockClosedForm_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    downBlockClosedForm S k hk = closedForm (downBlockForm S k hk)
      (downBlockForm_conj_symm S k hk) (fun u ↦ (downBlockForm_nonneg S k hk u).1) := by rfl

@[simp] theorem downBlockClosedForm_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (x y : downBlockFormSpace S k hk) :
    downBlockClosedForm S k hk x y = closedForm (downBlockForm S k hk)
      (downBlockForm_conj_symm S k hk) (fun u ↦ (downBlockForm_nonneg S k hk u).1) x y := by rfl

theorem upBlockClosedForm_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    upBlockClosedForm S k hk hdeg = closedForm (upBlockForm S k hk hdeg)
      (upBlockForm_conj_symm S k hk hdeg)
      (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1) := by rfl

@[simp] theorem upBlockClosedForm_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (x y : upBlockFormSpace S k hk hdeg) :
    upBlockClosedForm S k hk hdeg x y = closedForm (upBlockForm S k hk hdeg)
      (upBlockForm_conj_symm S k hk hdeg)
      (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1) x y := by rfl

theorem hodgeBlockClosedForm_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    hodgeBlockClosedForm S k hk hdeg = closedForm (hodgeBlockForm S k hk hdeg)
      (hodgeBlockForm_conj_symm S k hk hdeg)
      (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1) := by rfl

@[simp] theorem hodgeBlockClosedForm_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (x y : hodgeBlockFormSpace S k hk hdeg) :
    hodgeBlockClosedForm S k hk hdeg x y = closedForm (hodgeBlockForm S k hk hdeg)
      (hodgeBlockForm_conj_symm S k hk hdeg)
      (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1) x y := by rfl

/-- Friedrichs realization `(\mathbf{L}_k^-)^{\mathrm{F}}` of the down-Laplacian block. -/
@[expose] def downBlockFriedrichs (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : WeightedL2Cochain S k hk →ₗ.[ℂ] WeightedL2Cochain S k hk :=
  closableFormOp (downBlockForm S k hk) (downBlockForm_conj_symm S k hk)
    (fun u ↦ (downBlockForm_nonneg S k hk u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ downBlockForm_closable S k hk hdeg hf0 hfq)

/-- Friedrichs realization `(\mathbf{L}_k^+)^{\mathrm{F}}` of the up-Laplacian block. -/
@[expose] def upBlockFriedrichs (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : WeightedL2Cochain S k hk →ₗ.[ℂ] WeightedL2Cochain S k hk :=
  closableFormOp (upBlockForm S k hk hdeg) (upBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ upBlockForm_closable S k hk hdeg hf0 hfq)

/-- **Corollary (`cor:3-1-friedrichs`)**: Friedrichs realization `\Delta_k^{\mathrm{F}}`. -/
@[expose] def hodgeBlockFriedrichs (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : WeightedL2Cochain S k hk →ₗ.[ℂ] WeightedL2Cochain S k hk :=
  closableFormOp (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq)

/-- Contraction semigroup `e^{-t \Delta_k^{\mathrm{F}}}` generated by `-hodgeBlockFriedrichs`. -/
@[expose] def hodgeBlockSemigroup (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (t : ℝ≥0) :
    WeightedL2Cochain S k hk →L[ℂ] WeightedL2Cochain S k hk :=
  closableFormSemigroup (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq) t

theorem downBlockFriedrichs_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    downBlockFriedrichs S k hk hdeg = closableFormOp (downBlockForm S k hk)
      (downBlockForm_conj_symm S k hk) (fun u ↦ (downBlockForm_nonneg S k hk u).1)
      (dense_compactSkewCore S k hk)
      (fun _ hf0 hfq ↦ downBlockForm_closable S k hk hdeg hf0 hfq) := by rfl

theorem upBlockFriedrichs_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    upBlockFriedrichs S k hk hdeg = closableFormOp (upBlockForm S k hk hdeg)
      (upBlockForm_conj_symm S k hk hdeg) (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1)
      (dense_compactSkewCore S k hk)
      (fun _ hf0 hfq ↦ upBlockForm_closable S k hk hdeg hf0 hfq) := by rfl

theorem hodgeBlockFriedrichs_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    hodgeBlockFriedrichs S k hk hdeg = closableFormOp (hodgeBlockForm S k hk hdeg)
      (hodgeBlockForm_conj_symm S k hk hdeg) (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1)
      (dense_compactSkewCore S k hk)
      (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq) := by rfl

theorem hodgeBlockSemigroup_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (t : ℝ≥0) :
    hodgeBlockSemigroup S k hk hdeg t = closableFormSemigroup (hodgeBlockForm S k hk hdeg)
      (hodgeBlockForm_conj_symm S k hk hdeg) (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1)
      (dense_compactSkewCore S k hk)
      (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq) t := by rfl

theorem isSelfAdjoint_downBlockFriedrichs (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : IsSelfAdjoint (downBlockFriedrichs S k hk hdeg) :=
  isSelfAdjoint_closableFormOp (downBlockForm S k hk) (downBlockForm_conj_symm S k hk)
    (fun u ↦ (downBlockForm_nonneg S k hk u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ downBlockForm_closable S k hk hdeg hf0 hfq)

theorem isNonnegative_downBlockFriedrichs (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : (downBlockFriedrichs S k hk hdeg).IsNonnegative :=
  isNonnegative_closableFormOp (downBlockForm S k hk) (downBlockForm_conj_symm S k hk)
    (fun u ↦ (downBlockForm_nonneg S k hk u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ downBlockForm_closable S k hk hdeg hf0 hfq)

theorem isSelfAdjoint_upBlockFriedrichs (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : IsSelfAdjoint (upBlockFriedrichs S k hk hdeg) :=
  isSelfAdjoint_closableFormOp (upBlockForm S k hk hdeg) (upBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ upBlockForm_closable S k hk hdeg hf0 hfq)

theorem isNonnegative_upBlockFriedrichs (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : (upBlockFriedrichs S k hk hdeg).IsNonnegative :=
  isNonnegative_closableFormOp (upBlockForm S k hk hdeg) (upBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ upBlockForm_closable S k hk hdeg hf0 hfq)

theorem isSelfAdjoint_hodgeBlockFriedrichs (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : IsSelfAdjoint (hodgeBlockFriedrichs S k hk hdeg) :=
  isSelfAdjoint_closableFormOp (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq)

theorem isNonnegative_hodgeBlockFriedrichs (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) : (hodgeBlockFriedrichs S k hk hdeg).IsNonnegative :=
  isNonnegative_closableFormOp (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq)

theorem dense_hodgeBlockFriedrichs_domain (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    Dense ((hodgeBlockFriedrichs S k hk hdeg).domain : Set (WeightedL2Cochain S k hk)) :=
  dense_closableFormOp_domain (hodgeBlockForm S k hk hdeg) (hodgeBlockForm_conj_symm S k hk hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq)

theorem mem_rpow_half_downBlockFriedrichs_domain_iff (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) (u : WeightedL2Cochain S k hk) :
    u ∈ ((downBlockFriedrichs S k hk hdeg).rpow (isSelfAdjoint_downBlockFriedrichs S k hk hdeg)
        (isNonnegative_downBlockFriedrichs S k hk hdeg) (1 / 2)).domain ↔
      u ∈ Set.range (downBlockFormEmbed S k hk) :=
  mem_rpow_half_closableFormOp_domain_iff (downBlockForm S k hk) (downBlockForm_conj_symm S k hk)
    (fun u ↦ (downBlockForm_nonneg S k hk u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ downBlockForm_closable S k hk hdeg hf0 hfq) u

theorem mem_rpow_half_upBlockFriedrichs_domain_iff (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) (u : WeightedL2Cochain S k hk) :
    u ∈ ((upBlockFriedrichs S k hk hdeg).rpow (isSelfAdjoint_upBlockFriedrichs S k hk hdeg)
        (isNonnegative_upBlockFriedrichs S k hk hdeg) (1 / 2)).domain ↔
      u ∈ Set.range (upBlockFormEmbed S k hk hdeg) :=
  mem_rpow_half_closableFormOp_domain_iff (upBlockForm S k hk hdeg)
    (upBlockForm_conj_symm S k hk hdeg) (fun u ↦ (upBlockForm_nonneg S k hk hdeg u).1)
    (dense_compactSkewCore S k hk) (fun _ hf0 hfq ↦ upBlockForm_closable S k hk hdeg hf0 hfq) u

theorem mem_rpow_half_hodgeBlockFriedrichs_domain_iff (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) (hdeg : S.HasFiniteUpDegrees) (u : WeightedL2Cochain S k hk) :
    u ∈ ((hodgeBlockFriedrichs S k hk hdeg).rpow (isSelfAdjoint_hodgeBlockFriedrichs S k hk hdeg)
        (isNonnegative_hodgeBlockFriedrichs S k hk hdeg) (1 / 2)).domain ↔
      u ∈ Set.range (hodgeBlockFormEmbed S k hk hdeg) :=
  mem_rpow_half_closableFormOp_domain_iff (hodgeBlockForm S k hk hdeg)
    (hodgeBlockForm_conj_symm S k hk hdeg) (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1)
    (dense_compactSkewCore S k hk) (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq) u

theorem inner_rpow_half_hodgeBlockFriedrichs (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (x y : hodgeBlockFormSpace S k hk hdeg) :
    let A := hodgeBlockFriedrichs S k hk hdeg
    let hA := isSelfAdjoint_hodgeBlockFriedrichs S k hk hdeg
    let hA_nn := isNonnegative_hodgeBlockFriedrichs S k hk hdeg
    have hx : hodgeBlockFormEmbed S k hk hdeg x ∈ (A.rpow hA hA_nn (1 / 2)).domain :=
      (mem_rpow_half_hodgeBlockFriedrichs_domain_iff S k hk hdeg _).mpr ⟨x, rfl⟩
    have hy : hodgeBlockFormEmbed S k hk hdeg y ∈ (A.rpow hA hA_nn (1 / 2)).domain :=
      (mem_rpow_half_hodgeBlockFriedrichs_domain_iff S k hk hdeg _).mpr ⟨y, rfl⟩
    ⟪A.rpow hA hA_nn (1 / 2) ⟨hodgeBlockFormEmbed S k hk hdeg x, hx⟩,
      A.rpow hA hA_nn (1 / 2) ⟨hodgeBlockFormEmbed S k hk hdeg y, hy⟩⟫_ℂ =
      hodgeBlockClosedForm S k hk hdeg x y :=
  inner_rpow_half_closableFormOp (hodgeBlockForm S k hk hdeg)
    (hodgeBlockForm_conj_symm S k hk hdeg) (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1)
    (dense_compactSkewCore S k hk) (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq) x y

theorem eq_hodgeBlockFriedrichs_of_rpow_half (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees)
    {A : WeightedL2Cochain S k hk →ₗ.[ℂ] WeightedL2Cochain S k hk}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    (hdom : (A.rpow hA hA_nn (1 / 2)).domain = Set.range (hodgeBlockFormEmbed S k hk hdeg))
    (hnorm : ∀ x : hodgeBlockFormSpace S k hk hdeg,
      ‖A.rpow hA hA_nn (1 / 2)
        ⟨hodgeBlockFormEmbed S k hk hdeg x,
          (Set.ext_iff.mp hdom (hodgeBlockFormEmbed S k hk hdeg x)).mpr ⟨x, rfl⟩⟩‖ ^ 2 =
        (hodgeBlockClosedForm S k hk hdeg x x).re) :
    A = hodgeBlockFriedrichs S k hk hdeg :=
  eq_closableFormOp_of_rpow_half (hodgeBlockForm S k hk hdeg)
    (hodgeBlockForm_conj_symm S k hk hdeg) (fun u ↦ (hodgeBlockForm_nonneg S k hk hdeg u).1)
    (dense_compactSkewCore S k hk) (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hdeg hf0 hfq)
    hA hA_nn hdom hnorm

theorem friedrichsExtension_downBlockOp_eq (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (downBlockOp S k hk hlf).friedrichsExtension (downBlockOp_isFormalAdjoint S k hk hlf)
        (downBlockOp_isNonnegative S k hk hlf) =
      downBlockFriedrichs S k hk hlf.hasFiniteUpDegrees :=
  friedrichsExtension_eq_closableFormOp (downBlockForm S k hk) (downBlockForm_conj_symm S k hk)
    (fun u ↦ (downBlockForm_nonneg S k hk u).1) (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ downBlockForm_closable S k hk hlf.hasFiniteUpDegrees hf0 hfq)
    (T := downBlockOp S k hk hlf) rfl (inner_downBlockOp_eq_form S k hk hlf)

theorem friedrichsExtension_upBlockOp_eq (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (upBlockOp S k hk hlf).friedrichsExtension (upBlockOp_isFormalAdjoint S k hk hlf)
        (upBlockOp_isNonnegative S k hk hlf) =
      upBlockFriedrichs S k hk hlf.hasFiniteUpDegrees :=
  friedrichsExtension_eq_closableFormOp (upBlockForm S k hk hlf.hasFiniteUpDegrees)
    (upBlockForm_conj_symm S k hk hlf.hasFiniteUpDegrees)
    (fun u ↦ (upBlockForm_nonneg S k hk hlf.hasFiniteUpDegrees u).1)
    (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ upBlockForm_closable S k hk hlf.hasFiniteUpDegrees hf0 hfq)
    (T := upBlockOp S k hk hlf) rfl (inner_upBlockOp_eq_form S k hk hlf)

theorem friedrichsExtension_hodgeBlockOp_eq (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (hodgeBlockOp S k hk hlf).friedrichsExtension (hodgeBlockOp_isFormalAdjoint S k hk hlf)
        (hodgeBlockOp_isNonnegative S k hk hlf) =
      hodgeBlockFriedrichs S k hk hlf.hasFiniteUpDegrees :=
  friedrichsExtension_eq_closableFormOp (hodgeBlockForm S k hk hlf.hasFiniteUpDegrees)
    (hodgeBlockForm_conj_symm S k hk hlf.hasFiniteUpDegrees)
    (fun u ↦ (hodgeBlockForm_nonneg S k hk hlf.hasFiniteUpDegrees u).1)
    (dense_compactSkewCore S k hk)
    (fun _ hf0 hfq ↦ hodgeBlockForm_closable S k hk hlf.hasFiniteUpDegrees hf0 hfq)
    (T := hodgeBlockOp S k hk hlf) rfl (inner_hodgeBlockOp_eq_form S k hk hlf)

/-! #### Orthogonal direct sum `L^{\mathrm{F}} = \bigoplus_{k=0}^n \Delta_k^{\mathrm{F}}` -/

private abbrev TotalFormCore (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees) :=
  FormCore (hodgeTotalForm S hdeg) (hodgeTotalForm_conj_symm S hdeg) (hodgeTotalForm_nonneg S hdeg)

private abbrev BlockFormCore (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (k : Fin (n + 1)) :=
  FormCore (hodgeBlockForm S k.1 (Nat.le_of_lt_succ k.2) hdeg)
    (hodgeBlockForm_conj_symm S k.1 (Nat.le_of_lt_succ k.2) hdeg)
    (fun u ↦ (hodgeBlockForm_nonneg S k.1 (Nat.le_of_lt_succ k.2) hdeg u).1)

private def totalToBlockCoreLM (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (k : Fin (n + 1)) : TotalFormCore S hdeg →ₗ[ℂ] BlockFormCore S hdeg k where
  toFun u := ⟨⟨u.val.1 k, u.val.2 k⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private theorem totalToBlockCoreLM_val (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (k : Fin (n + 1)) (u : TotalFormCore S hdeg) :
    (totalToBlockCoreLM S hdeg k u).val = ⟨u.val.1 k, u.val.2 k⟩ := rfl

private theorem norm_totalToBlockCoreLM_le (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (k : Fin (n + 1)) (u : TotalFormCore S hdeg) :
    ‖totalToBlockCoreLM S hdeg k u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [FormCore.norm_sq_eq, FormCore.norm_sq_eq, totalToBlockCoreLM_val,
    hodgeTotalForm_eq_sum_hodgeBlockForm, Complex.re_sum, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_add_distrib]
  exact Finset.single_le_sum
    (f := fun j : Fin (n + 1) ↦
      (hodgeBlockForm S j.1 (Nat.le_of_lt_succ j.2) hdeg
        ⟨u.val.1 j, u.val.2 j⟩ ⟨u.val.1 j, u.val.2 j⟩).re + ‖u.val.1 j‖ ^ 2)
    (fun j _ ↦ add_nonneg (hodgeBlockForm_nonneg S j.1 _ hdeg _).1 (sq_nonneg _))
    (Finset.mem_univ k)

private def totalToBlockCoreCLM (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (k : Fin (n + 1)) : TotalFormCore S hdeg →L[ℂ] BlockFormCore S hdeg k :=
  (totalToBlockCoreLM S hdeg k).mkContinuous 1 (norm_totalToBlockCoreLM_le S hdeg k)

@[simp] private theorem totalToBlockCoreCLM_val (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (k : Fin (n + 1)) (u : TotalFormCore S hdeg) :
    (totalToBlockCoreCLM S hdeg k u).val = ⟨u.val.1 k, u.val.2 k⟩ := rfl

private def blockToTotalVec (S : WeightedFlagComplex V n) (k : Fin (n + 1))
    (w : WeightedL2Cochain S k.1 (Nat.le_of_lt_succ k.2)) : TotalWeightedCochain S :=
  WithLp.toLp 2 fun j : Fin (n + 1) ↦ if h : j = k then h ▸ w else 0

@[simp] private theorem blockToTotalVec_apply_same (S : WeightedFlagComplex V n)
    (k : Fin (n + 1)) (w : WeightedL2Cochain S k.1 (Nat.le_of_lt_succ k.2)) :
    blockToTotalVec S k w k = w := by
  simp [blockToTotalVec]

private theorem blockToTotalVec_apply_ne (S : WeightedFlagComplex V n) {j k : Fin (n + 1)}
    (hjk : j ≠ k) (w : WeightedL2Cochain S k.1 (Nat.le_of_lt_succ k.2)) :
    blockToTotalVec S k w j = 0 := by
  simp [blockToTotalVec, hjk]

private theorem blockToTotalVec_mem_core (S : WeightedFlagComplex V n) (k : Fin (n + 1))
    (u : compactSkewCore S k.1 (Nat.le_of_lt_succ k.2)) :
    blockToTotalVec S k u.1 ∈ compactTotalCore S := fun j ↦ by
  by_cases h : j = k
  · subst h; simpa only [blockToTotalVec_apply_same] using u.2
  · rw [blockToTotalVec_apply_ne S h]
    exact (compactSkewCore S j.1 (Nat.le_of_lt_succ j.2)).zero_mem

private def blockToTotalCoreLM (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (k : Fin (n + 1)) : BlockFormCore S hdeg k →ₗ[ℂ] TotalFormCore S hdeg where
  toFun u := ⟨⟨blockToTotalVec S k u.val.1, blockToTotalVec_mem_core S k u.val⟩⟩
  map_add' u v := FormCore.ext <| Subtype.ext <| PiLp.ext fun j ↦ by
    by_cases h : j = k
    · subst h; simp
    · simp [blockToTotalVec_apply_ne S h]
  map_smul' c u := FormCore.ext <| Subtype.ext <| PiLp.ext fun j ↦ by
    by_cases h : j = k
    · subst h; simp
    · simp [blockToTotalVec_apply_ne S h]

private theorem norm_blockToTotalCoreLM_le (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (k : Fin (n + 1)) (u : BlockFormCore S hdeg k) :
    ‖blockToTotalCoreLM S hdeg k u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [FormCore.norm_sq_eq, FormCore.norm_sq_eq, hodgeTotalForm_eq_sum_hodgeBlockForm,
    Complex.re_sum, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib, Finset.sum_eq_single k]
  · have hcoord : (⟨(blockToTotalCoreLM S hdeg k u).val.1 k,
        (blockToTotalCoreLM S hdeg k u).val.2 k⟩ :
        compactSkewCore S k.1 (Nat.le_of_lt_succ k.2)) = u.val :=
      Subtype.ext (blockToTotalVec_apply_same S k u.val.1)
    have hval : (blockToTotalCoreLM S hdeg k u).val.1 k = u.val.1 :=
      blockToTotalVec_apply_same S k u.val.1
    rw [hcoord, hval]
  · intro j _ hjk
    have h0 : (⟨(blockToTotalCoreLM S hdeg k u).val.1 j,
        (blockToTotalCoreLM S hdeg k u).val.2 j⟩ :
        compactSkewCore S j.1 (Nat.le_of_lt_succ j.2)) = 0 :=
      Subtype.ext (blockToTotalVec_apply_ne S hjk u.val.1)
    have hval0 : (blockToTotalCoreLM S hdeg k u).val.1 j = 0 :=
      blockToTotalVec_apply_ne S hjk u.val.1
    rw [h0, hval0]; simp
  · intro hk; exact absurd (Finset.mem_univ k) hk

private def blockToTotalCoreCLM (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (k : Fin (n + 1)) : BlockFormCore S hdeg k →L[ℂ] TotalFormCore S hdeg :=
  (blockToTotalCoreLM S hdeg k).mkContinuous 1 (norm_blockToTotalCoreLM_le S hdeg k)

@[simp] private theorem blockToTotalCoreCLM_val_apply_same (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (k : Fin (n + 1)) (u : BlockFormCore S hdeg k) :
    (blockToTotalCoreCLM S hdeg k u).val.1 k = u.val.1 :=
  blockToTotalVec_apply_same S k u.val.1

private theorem blockToTotalCoreCLM_val_apply_ne (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) {j k : Fin (n + 1)} (hjk : j ≠ k)
    (u : BlockFormCore S hdeg k) :
    (blockToTotalCoreCLM S hdeg k u).val.1 j = 0 :=
  blockToTotalVec_apply_ne S hjk u.val.1

/-- Continuous coordinate projection from `hodgeTotalFormSpace` to `hodgeBlockFormSpace`. -/
def hodgeTotalFormProj (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (k : Fin (n + 1)) :
    hodgeTotalFormSpace S hdeg →L[ℂ] hodgeBlockFormSpace S k.1 (Nat.le_of_lt_succ k.2) hdeg :=
  (totalToBlockCoreCLM S hdeg k).completion

/-- Continuous coordinate inclusion from `hodgeBlockFormSpace` into `hodgeTotalFormSpace`. -/
def hodgeBlockFormIncl (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (k : Fin (n + 1)) :
    hodgeBlockFormSpace S k.1 (Nat.le_of_lt_succ k.2) hdeg →L[ℂ] hodgeTotalFormSpace S hdeg :=
  (blockToTotalCoreCLM S hdeg k).completion

theorem hodgeTotalFormProj_incl_self (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (k : Fin (n + 1)) (v : hodgeBlockFormSpace S k.1 (Nat.le_of_lt_succ k.2) hdeg) :
    hodgeTotalFormProj S hdeg k (hodgeBlockFormIncl S hdeg k v) = v := by
  refine UniformSpace.Completion.induction_on v
    (isClosed_eq ((hodgeTotalFormProj S hdeg k).continuous.comp
      (hodgeBlockFormIncl S hdeg k).continuous) continuous_id) fun u ↦ ?_
  simp only [hodgeTotalFormProj, hodgeBlockFormIncl, ContinuousLinearMap.completion_apply_coe]
  congr 1; apply FormCore.ext; apply Subtype.ext
  simp

theorem hodgeTotalFormProj_incl_ne (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    {j k : Fin (n + 1)} (hjk : j ≠ k)
    (v : hodgeBlockFormSpace S k.1 (Nat.le_of_lt_succ k.2) hdeg) :
    hodgeTotalFormProj S hdeg j (hodgeBlockFormIncl S hdeg k v) = 0 := by
  refine UniformSpace.Completion.induction_on v
    (isClosed_eq ((hodgeTotalFormProj S hdeg j).continuous.comp
      (hodgeBlockFormIncl S hdeg k).continuous) continuous_const) fun u ↦ ?_
  simp only [hodgeTotalFormProj, hodgeBlockFormIncl, ContinuousLinearMap.completion_apply_coe]
  have h0 : totalToBlockCoreCLM S hdeg j (blockToTotalCoreCLM S hdeg k u) = 0 :=
    FormCore.ext <| Subtype.ext <| by
      simp [blockToTotalCoreCLM_val_apply_ne S hdeg hjk]
  rw [h0]; exact UniformSpace.Completion.coe_zero

theorem sum_hodgeBlockFormIncl_proj (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (x : hodgeTotalFormSpace S hdeg) :
    ∑ k : Fin (n + 1), hodgeBlockFormIncl S hdeg k (hodgeTotalFormProj S hdeg k x) = x := by
  let F : hodgeTotalFormSpace S hdeg →L[ℂ] hodgeTotalFormSpace S hdeg :=
    ∑ k : Fin (n + 1), (hodgeBlockFormIncl S hdeg k).comp (hodgeTotalFormProj S hdeg k)
  suffices hFx : F x = x by
    simpa only [F, sum_apply, ContinuousLinearMap.comp_apply] using hFx
  refine UniformSpace.Completion.induction_on x (isClosed_eq F.continuous continuous_id) fun u ↦ ?_
  simp only [F, sum_apply, ContinuousLinearMap.comp_apply,
    hodgeBlockFormIncl, hodgeTotalFormProj, ContinuousLinearMap.completion_apply_coe]
  have hsum_coe : ∀ (s : Finset (Fin (n + 1))) (g : Fin (n + 1) → TotalFormCore S hdeg),
      (∑ k ∈ s, (g k : hodgeTotalFormSpace S hdeg)) =
        ((∑ k ∈ s, g k : TotalFormCore S hdeg) : hodgeTotalFormSpace S hdeg) := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [UniformSpace.Completion.coe_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, UniformSpace.Completion.coe_add]
  rw [hsum_coe]; congr 1
  let valHom : TotalFormCore S hdeg →+ TotalWeightedCochain S :=
    ⟨⟨fun w ↦ (w.val : TotalWeightedCochain S), rfl⟩, fun _ _ ↦ rfl⟩
  apply FormCore.ext; apply Subtype.ext; apply PiLp.ext; intro j
  change (valHom (∑ k : Fin (n + 1), _)).ofLp j = (u.val : TotalWeightedCochain S).ofLp j
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [valHom]
  · intro k _ hkj
    change (blockToTotalCoreCLM S hdeg k (totalToBlockCoreCLM S hdeg k u)).val.1 j = 0
    exact blockToTotalCoreCLM_val_apply_ne S hdeg (Ne.symm hkj) _
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem hodgeTotalFormEmbed_apply_coord (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (x : hodgeTotalFormSpace S hdeg) (k : Fin (n + 1)) :
    hodgeTotalFormEmbed S hdeg x k =
      hodgeBlockFormEmbed S k.1 (Nat.le_of_lt_succ k.2) hdeg (hodgeTotalFormProj S hdeg k x) := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq ((PiLp.continuous_apply 2 _ k).comp (hodgeTotalFormEmbed S hdeg).continuous)
      ((hodgeBlockFormEmbed S k.1 (Nat.le_of_lt_succ k.2) hdeg).continuous.comp
        (hodgeTotalFormProj S hdeg k).continuous)) fun u ↦ ?_
  simp [hodgeTotalFormProj]

theorem hodgeTotalFormSpace_inner_eq_sum (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (x y : hodgeTotalFormSpace S hdeg) :
    ⟪x, y⟫_ℂ = ∑ k : Fin (n + 1),
      ⟪hodgeTotalFormProj S hdeg k x, hodgeTotalFormProj S hdeg k y⟫_ℂ := by
  refine UniformSpace.Completion.induction_on y
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.inner (hodgeTotalFormProj S hdeg k).continuous)) fun v ↦ ?_
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_finsetSum Finset.univ fun k _ ↦
        (hodgeTotalFormProj S hdeg k).continuous.inner continuous_const)) fun u ↦ ?_
  simp only [hodgeTotalFormProj, ContinuousLinearMap.completion_apply_coe,
    UniformSpace.Completion.inner_coe, FormCore.inner_eq, hodgeTotalForm_eq_sum_hodgeBlockForm,
    PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

theorem hodgeTotalClosedForm_eq_sum_hodgeBlockClosedForm (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (x y : hodgeTotalFormSpace S hdeg) :
    hodgeTotalClosedForm S hdeg x y = ∑ k : Fin (n + 1),
      hodgeBlockClosedForm S k.1 (Nat.le_of_lt_succ k.2) hdeg
        (hodgeTotalFormProj S hdeg k x) (hodgeTotalFormProj S hdeg k y) := by
  rw [hodgeTotalClosedForm_apply, closedForm_apply]
  simp_rw [← hodgeTotalFormEmbed_apply]
  rw [hodgeTotalFormSpace_inner_eq_sum, PiLp.inner_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hodgeBlockClosedForm_apply, closedForm_apply]
  simp_rw [← hodgeBlockFormEmbed_apply, hodgeTotalFormEmbed_apply_coord]

/-- **Corollary (`cor:3-1-friedrichs`)**: characterization of the total form domain as the direct
sum of the block form domains. -/
theorem mem_range_hodgeTotalFormEmbed_iff (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (u : TotalWeightedCochain S) :
    u ∈ Set.range (hodgeTotalFormEmbed S hdeg) ↔
      ∀ k : Fin (n + 1),
        u k ∈ Set.range (hodgeBlockFormEmbed S k.1 (Nat.le_of_lt_succ k.2) hdeg) := by
  constructor
  · rintro ⟨x, rfl⟩ k
    exact ⟨hodgeTotalFormProj S hdeg k x, (hodgeTotalFormEmbed_apply_coord S hdeg x k).symm⟩
  · intro hk
    choose y hy using hk
    refine ⟨∑ k : Fin (n + 1), hodgeBlockFormIncl S hdeg k (y k), PiLp.ext fun j ↦ ?_⟩
    rw [hodgeTotalFormEmbed_apply_coord, map_sum, Finset.sum_eq_single j]
    · rw [hodgeTotalFormProj_incl_self]; exact hy j
    · intro k _ hkj; rw [hodgeTotalFormProj_incl_ne S hdeg (Ne.symm hkj)]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Corollary (`cor:3-1-friedrichs`)**, domain decomposition: `u ∈ D(L^{\mathrm{F}})` iff each
coordinate `u k` lies in `D(\Delta_k^{\mathrm{F}})`. -/
theorem hodgeTotalFriedrichs_domain_iff (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (u : TotalWeightedCochain S) :
    u ∈ (hodgeTotalFriedrichs S hdeg).domain ↔
      ∀ k : Fin (n + 1),
        u k ∈ (hodgeBlockFriedrichs S k.1 (Nat.le_of_lt_succ k.2) hdeg).domain := by
  rw [hodgeTotalFriedrichs_def, closableFormOp_def, MagneticSchrodinger.mem_formOperator_domain_iff]
  constructor
  · rintro ⟨x, hx, f, hf⟩ k
    rw [hodgeBlockFriedrichs_def, closableFormOp_def,
      MagneticSchrodinger.mem_formOperator_domain_iff]
    refine ⟨hodgeTotalFormProj S hdeg k x, ?_, f k, fun v ↦ ?_⟩
    · rw [← hodgeBlockFormEmbed_apply, ← hodgeTotalFormEmbed_apply_coord,
        hodgeTotalFormEmbed_apply, hx]
    · have hfw := hf (hodgeBlockFormIncl S hdeg k v)
      change hodgeTotalClosedForm S hdeg (hodgeBlockFormIncl S hdeg k v) x =
        ⟪hodgeTotalFormEmbed S hdeg (hodgeBlockFormIncl S hdeg k v), f⟫_ℂ at hfw
      rw [hodgeTotalClosedForm_eq_sum_hodgeBlockClosedForm, PiLp.inner_apply,
        Finset.sum_eq_single k, Finset.sum_eq_single k] at hfw
      · rw [hodgeTotalFormEmbed_apply_coord, hodgeTotalFormProj_incl_self] at hfw
        simpa only [hodgeBlockClosedForm_apply, hodgeBlockFormEmbed_apply] using hfw
      · intro j _ hjk
        rw [hodgeTotalFormEmbed_apply_coord, hodgeTotalFormProj_incl_ne S hdeg hjk, map_zero,
          inner_zero_left]
      · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro j _ hjk
        rw [hodgeTotalFormProj_incl_ne S hdeg hjk, map_zero, zero_apply]
      · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro hk
    have hex : ∀ k : Fin (n + 1), ∃ (xk : hodgeBlockFormSpace S k.1 (Nat.le_of_lt_succ k.2) hdeg)
        (fk : WeightedL2Cochain S k.1 (Nat.le_of_lt_succ k.2)),
        hodgeBlockFormEmbed S k.1 (Nat.le_of_lt_succ k.2) hdeg xk = u k ∧
        ∀ v, hodgeBlockClosedForm S k.1 (Nat.le_of_lt_succ k.2) hdeg v xk =
          ⟪hodgeBlockFormEmbed S k.1 (Nat.le_of_lt_succ k.2) hdeg v, fk⟫_ℂ := fun k ↦ by
      have h := (MagneticSchrodinger.mem_formOperator_domain_iff
        (injective_formEmbed (fun _ hf0 hfq ↦
          hodgeBlockForm_closable S k.1 (Nat.le_of_lt_succ k.2) hdeg hf0 hfq))
        (denseRange_formEmbed (dense_compactSkewCore S k.1 (Nat.le_of_lt_succ k.2)))
        (u k)).mp (hk k)
      obtain ⟨xk, hxk, fk, hfk⟩ := h
      exact ⟨xk, fk, hxk, hfk⟩
    choose xk fk hxk hfk using hex
    let x := ∑ k : Fin (n + 1), hodgeBlockFormIncl S hdeg k (xk k)
    have hx_proj : ∀ k : Fin (n + 1), hodgeTotalFormProj S hdeg k x = xk k := fun k ↦ by
      dsimp only [x]; rw [map_sum, Finset.sum_eq_single k]
      · exact hodgeTotalFormProj_incl_self S hdeg k (xk k)
      · intro j _ hjk; exact hodgeTotalFormProj_incl_ne S hdeg (Ne.symm hjk) (xk j)
      · intro hk; exact absurd (Finset.mem_univ k) hk
    refine ⟨x, PiLp.ext fun k ↦ ?_, WithLp.toLp 2 fk, fun v ↦ ?_⟩
    · change hodgeTotalFormEmbed S hdeg x k = u k
      rw [hodgeTotalFormEmbed_apply_coord, hx_proj k]; exact hxk k
    · change hodgeTotalClosedForm S hdeg v x = ⟪hodgeTotalFormEmbed S hdeg v, WithLp.toLp 2 fk⟫_ℂ
      rw [hodgeTotalClosedForm_eq_sum_hodgeBlockClosedForm, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hodgeTotalFormEmbed_apply_coord, hx_proj k]
      exact hfk k (hodgeTotalFormProj S hdeg k v)

/-- **Corollary (`cor:3-1-friedrichs`)**, orthogonal direct-sum action:
`(L^{\mathrm{F}} u)_k = \Delta_k^{\mathrm{F}} u_k`. -/
theorem hodgeTotalFriedrichs_apply_coord (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (u : (hodgeTotalFriedrichs S hdeg).domain) (k : Fin (n + 1)) :
    hodgeTotalFriedrichs S hdeg u k =
      hodgeBlockFriedrichs S k.1 (Nat.le_of_lt_succ k.2) hdeg
        ⟨u.1 k, (hodgeTotalFriedrichs_domain_iff S hdeg u.1).mp u.2 k⟩ := by
  obtain ⟨x, hx, hf⟩ := MagneticSchrodinger.exists_preimage_formOperator
    (injective_formEmbed (fun _ hf0 hfq ↦ hodgeTotalForm_closable S hdeg hf0 hfq))
    (denseRange_formEmbed (dense_compactTotalCore S)) u
  refine (MagneticSchrodinger.formOperator_apply_eq
    (injective_formEmbed (fun _ hf0 hfq ↦
      hodgeBlockForm_closable S k.1 (Nat.le_of_lt_succ k.2) hdeg hf0 hfq))
    (denseRange_formEmbed (dense_compactSkewCore S k.1 (Nat.le_of_lt_succ k.2)))
    ⟨u.1 k, (hodgeTotalFriedrichs_domain_iff S hdeg u.1).mp u.2 k⟩
    (x := hodgeTotalFormProj S hdeg k x) (f := hodgeTotalFriedrichs S hdeg u k) ?_ ?_).symm
  · rw [← hodgeBlockFormEmbed_apply, ← hodgeTotalFormEmbed_apply_coord,
      hodgeTotalFormEmbed_apply, hx]
  · intro v
    have hfw := hf (hodgeBlockFormIncl S hdeg k v)
    change hodgeTotalClosedForm S hdeg (hodgeBlockFormIncl S hdeg k v) x =
      ⟪hodgeTotalFormEmbed S hdeg (hodgeBlockFormIncl S hdeg k v),
        hodgeTotalFriedrichs S hdeg u⟫_ℂ at hfw
    rw [hodgeTotalClosedForm_eq_sum_hodgeBlockClosedForm, PiLp.inner_apply,
      Finset.sum_eq_single k, Finset.sum_eq_single k] at hfw
    · rw [hodgeTotalFormEmbed_apply_coord, hodgeTotalFormProj_incl_self] at hfw
      simpa only [hodgeBlockClosedForm_apply, hodgeBlockFormEmbed_apply] using hfw
    · intro j _ hjk
      rw [hodgeTotalFormEmbed_apply_coord, hodgeTotalFormProj_incl_ne S hdeg hjk, map_zero,
        inner_zero_left]
    · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j _ hjk
      rw [hodgeTotalFormProj_incl_ne S hdeg hjk, map_zero, zero_apply]
    · intro hk; exact absurd (Finset.mem_univ k) hk

end BlockFriedrichs

end Papers.arxiv_2510_15546

end
