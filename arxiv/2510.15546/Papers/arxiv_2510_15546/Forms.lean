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

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_15546.Coboundary

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FinCases

/-!
# Total Cochain Space, Gauss–Bonnet Operator, Block Laplacians, and Closable Forms

Formalizes Sections 4.1–4.2 (first part) of Ennaceur and Jadlaoui (`arXiv:2510.15546`,
`eq:2-4-1`, `rmk:2-4-1`, `prop:2-5-1`, `cor:3-1`):

1. **Total Hilbert space & compact core**: `TotalWeightedCochain`, `compactTotalCore`, and
   `dense_compactTotalCore`.
2. **Weighted operators**: `finite_support_coboundary_of_isLocallyFinite`, `coboundaryWeighted`,
   `codifferentialWeighted`, `downBlockFun`, `upBlockFun`, `hodgeBlockFun`, `dTotal`, `δTotal`,
   `gaussBonnetTotal`, locally finite `LinearPMap` blocks (`downBlockOp`, `upBlockOp`,
   `hodgeBlockOp`, `hodgeTotalOp`), and `hodgeTotalOp_eq_gaussBonnet_sq` (`eq:2-4-1`).
3. **Local coordinate formulas (`rmk:2-4-1`)**: `downBlockFun_eq`, `upBlockFun_eq`, and
   `summable_upBlockFun_term`.
4. **Green's identity & closable forms (`prop:2-5-1`, `cor:3-1`)**: `inner_dTotal_eq_codiffTotal`,
   `inner_coboundaryWeighted_eq_codiffWeighted`, operator symmetry/nonnegativity, and closability
   of `hodgeTotalForm`, `hodgeBlockForm`, `downBlockForm`, and `upBlockForm`.
5. **Intended-domain witness**: `triangleFlagComplex_forms_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2510_15546

/-! ### 1. Total Hilbert space and compactly supported core -/

noncomputable section TotalHilbertSpace

variable {V : Type*} {n : ℕ}

/-- Total weighted cochain Hilbert space `\mathcal{H} = \bigoplus_{k=0}^n \ell^2(m_k)`. -/
abbrev TotalWeightedCochain (S : WeightedFlagComplex V n) : Type _ :=
  PiLp 2 (fun k : Fin (n + 1) ↦ WeightedL2Cochain S k.1 (Nat.le_of_lt_succ k.2))

/-- Compactly supported skew total core `\mathcal{C}_c^\bullet(V) \subset \mathcal{H}`. -/
def compactTotalCore (S : WeightedFlagComplex V n) : Submodule ℂ (TotalWeightedCochain S) where
  carrier := { f | ∀ k : Fin (n + 1), f k ∈ compactSkewCore S k.1 (Nat.le_of_lt_succ k.2) }
  zero_mem' k := (compactSkewCore S k.1 (Nat.le_of_lt_succ k.2)).zero_mem
  add_mem' {_ _} hf hg k := (compactSkewCore S k.1 (Nat.le_of_lt_succ k.2)).add_mem (hf k) (hg k)
  smul_mem' c {_} hf k := (compactSkewCore S k.1 (Nat.le_of_lt_succ k.2)).smul_mem c (hf k)

@[simp] theorem mem_compactTotalCore_iff {S : WeightedFlagComplex V n}
    {f : TotalWeightedCochain S} : f ∈ compactTotalCore S ↔
      ∀ k : Fin (n + 1), f k ∈ compactSkewCore S k.1 (Nat.le_of_lt_succ k.2) := Iff.rfl

/-- Density of `compactTotalCore S` in `TotalWeightedCochain S`. -/
theorem dense_compactTotalCore (S : WeightedFlagComplex V n) :
    Dense (compactTotalCore S : Set (TotalWeightedCochain S)) := by
  classical
  rw [Metric.dense_iff]; intro f ε hε
  have hεk : 0 < ε / (n + 1 : ℝ) := div_pos hε (by positivity)
  have hex : ∀ k : Fin (n + 1), ∃ g ∈ compactSkewCore S k.1 (Nat.le_of_lt_succ k.2),
      dist g (f k) < ε / (n + 1 : ℝ) := fun k ↦ by
    obtain ⟨g, hb, hm⟩ := Metric.dense_iff.mp
      (dense_compactSkewCore S k.1 (Nat.le_of_lt_succ k.2)) (f k) (ε / (n + 1 : ℝ)) hεk
    exact ⟨g, hm, Metric.mem_ball.mp hb⟩
  choose g hg_mem hg_dist using hex
  refine ⟨WithLp.toLp 2 g, ?_, fun k ↦ hg_mem k⟩
  rw [Metric.mem_ball]; refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_; rw [PiLp.dist_sq_eq_of_L2]
  calc ∑ k : Fin (n + 1), dist ((WithLp.toLp 2 g) k) (f k) ^ 2
      < ∑ _ : Fin (n + 1), (ε / (n + 1 : ℝ)) ^ 2 :=
        Finset.sum_lt_sum (fun k _ ↦ pow_le_pow_left₀ dist_nonneg (hg_dist k).le 2)
          ⟨0, Finset.mem_univ _, pow_lt_pow_left₀ (hg_dist 0) dist_nonneg (by norm_num)⟩
    _ = ε ^ 2 / (n + 1 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
        field_simp
    _ ≤ ε ^ 2 := div_le_self (sq_nonneg ε) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])

end TotalHilbertSpace

/-! ### 2. Degreewise weighted operators and core total maps -/

noncomputable section WeightedOperators

variable {V : Type*} {n : ℕ}

theorem WeightedL2Cochain.toCochain_injective {S : WeightedFlagComplex V n} {k : ℕ} {hk : k ≤ n} :
    Function.Injective (WeightedL2Cochain.toCochain (S := S) (k := k) (hk := hk)) :=
  fun f g hfg ↦ by
  apply WeightedL2Cochain.ext; apply Subtype.ext; ext x
  rw [toSkewLp_apply_eq_sqrt_mul_toCochain f x, toSkewLp_apply_eq_sqrt_mul_toCochain g x, hfg]

theorem summable_codifferential_term {S : WeightedFlagComplex V n} {k : ℕ}
    {g : OrderedClique S.graph.toSimpleGraph (k + 1) → ℂ} (hgsupp : (Function.support g).Finite)
    (x : OrderedClique S.graph.toSimpleGraph k) :
    Summable fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
      (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) * g (x.insertAt 0 z.1 z.2) := by
  have hinj : Function.Injective
      (fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦ x.insertAt 0 z.1 z.2) :=
    fun _ _ h ↦ Subtype.ext (by simpa using congr_arg (fun y ↦ y.1 0) h)
  have hfin : (Function.support fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
      (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) * g (x.insertAt 0 z.1 z.2)).Finite :=
    (hgsupp.preimage hinj.injOn).subset fun _ hz ↦ right_ne_zero_of_mul hz
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun _ hz ↦ by
    by_contra hne; exact hz (hfin.mem_toFinset.mpr hne)

/-- Under `S.graph.IsLocallyFinite`, `coboundary` preserves finite support. -/
theorem finite_support_coboundary_of_isLocallyFinite {S : WeightedFlagComplex V n}
    (hlf : S.graph.IsLocallyFinite) {k : ℕ} {f : OrderedClique S.graph.toSimpleGraph k → ℂ}
    (hfsupp : (Function.support f).Finite) :
    (Function.support (coboundary S.graph.toSimpleGraph k f)).Finite := by
  let G := S.graph.toSimpleGraph
  let T : Set V := ⋃ y ∈ hfsupp.toFinset, insert (y.1 0) (G.neighborSet (y.1 0))
  have hT : T.Finite := hfsupp.toFinset.finite_toSet.biUnion fun y _ ↦ (hlf (y.1 0)).insert _
  have hset : { x : OrderedClique G (k + 1) | ∀ j, x.1 j ∈ T }.Finite :=
    (Set.Finite.pi' fun _ ↦ hT).preimage Subtype.val_injective.injOn
  refine hset.subset fun x hx ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i : Fin (k + 2), f (x.face i) ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (Finset.sum_eq_zero fun i _ ↦ by simp [hall i])
  intro j; refine Set.mem_biUnion (hfsupp.mem_toFinset.mpr hi) ?_
  by_cases hj : j = i.succAbove 0
  · exact Or.inl (by simp [hj])
  · exact Or.inr (by simpa [SimpleGraph.mem_neighborSet] using x.adj (Ne.symm hj))

/-- Under `S.HasFiniteUpDegrees`, `coboundaryWeighted` embeds `compactSkewCore` at degree
`k < n` into `WeightedL2Cochain S (k + 1)`. -/
def coboundaryWeighted (S : WeightedFlagComplex V n) (k : ℕ) (hk : k < n)
    (hdeg : S.HasFiniteUpDegrees) (f : WeightedL2Cochain S k (Nat.le_of_lt hk))
    (hf : f ∈ compactSkewCore S k (Nat.le_of_lt hk)) :
    WeightedL2Cochain S (k + 1) (Nat.succ_le_of_lt hk) :=
  let c : OrderedClique S.graph.toSimpleGraph (k + 1) → ℂ := fun x ↦
    (Real.sqrt (S.weightOnClique x / (k + 2).factorial) : ℂ) *
      coboundary S.graph.toSimpleGraph k f.toCochain x
  have hmem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hsum_i : ∀ i : Fin (k + 2),
        Summable fun x : OrderedClique S.graph.toSimpleGraph (k + 1) ↦
          S.weightOnClique x * ‖f.toCochain (x.face i)‖ ^ 2 := fun i ↦ by
      rw [← (cliqueExtensionEquiv S.graph.toSimpleGraph k i).summable_iff]
      refine (summable_sigma_of_nonneg fun _ ↦
        mul_nonneg (S.weightOnClique_nonneg _) (sq_nonneg _)).mpr ⟨fun y ↦ ?_, ?_⟩
      · exact ((hdeg hk y).mul_right _).congr fun z ↦ by
          dsimp; rw [S.weightOnClique_insertAt_eq y i z.1 z.2, y.face_insertAt_self i z.1 z.2]
      · refine summable_of_ne_finset_zero (s := hf.toFinset) fun y hy ↦ ?_
        have hfy : f.toCochain y = 0 := by by_contra hne; exact hy (hf.mem_toFinset.mpr hne)
        simp [hfy]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
      (summable_sum (s := Finset.univ) fun i _ ↦
        (hsum_i i).mul_left ((k + 2 : ℝ) / (k + 2).factorial))
    have htri : ‖coboundary S.graph.toSimpleGraph k f.toCochain x‖ ≤
        ∑ i : Fin (k + 2), ‖f.toCochain (x.face i)‖ :=
      (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun _ _ ↦ by simp
    have hcs : ‖coboundary S.graph.toSimpleGraph k f.toCochain x‖ ^ 2 ≤
        (k + 2 : ℝ) * ∑ i : Fin (k + 2), ‖f.toCochain (x.face i)‖ ^ 2 := by
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] using
        (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (sq_sum_le_card_mul_sum_sq
          (s := (Finset.univ : Finset (Fin (k + 2)))) (f := fun i ↦ ‖f.toCochain (x.face i)‖))
    have hw : 0 ≤ S.weightOnClique x / (k + 2).factorial :=
      div_nonneg (S.weightOnClique_nonneg x) (Nat.cast_nonneg _)
    calc ‖c x‖ ^ 2 = (S.weightOnClique x / (k + 2).factorial) *
          ‖coboundary S.graph.toSimpleGraph k f.toCochain x‖ ^ 2 := by
          simp only [c, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt hw]
      _ ≤ (S.weightOnClique x / (k + 2).factorial) *
            ((k + 2 : ℝ) * ∑ i : Fin (k + 2), ‖f.toCochain (x.face i)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hw
      _ = ∑ i : Fin (k + 2), ((k + 2 : ℝ) / (k + 2).factorial) *
            (S.weightOnClique x * ‖f.toCochain (x.face i)‖ ^ 2) := by
          rw [← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  ⟨⟨⟨c, hmem⟩, fun x π ↦ by
    simp only [c, S.weightOnClique_permute]
    rw [isSkewCochain_coboundary (isSkewCochain_toCochain f) x π]; ring⟩⟩

@[simp] theorem toCochain_coboundaryWeighted (S : WeightedFlagComplex V n) (k : ℕ) (hk : k < n)
    (hdeg : S.HasFiniteUpDegrees) (f : WeightedL2Cochain S k (Nat.le_of_lt hk))
    (hf : f ∈ compactSkewCore S k (Nat.le_of_lt hk)) :
    (coboundaryWeighted S k hk hdeg f hf).toCochain =
      coboundary S.graph.toSimpleGraph k f.toCochain := by
  ext x; exact mul_div_cancel_left₀ _
    (Complex.ofReal_ne_zero.mpr (sqrt_weight_div_factorial_pos S (Nat.succ_le_of_lt hk) x).ne')

theorem coboundaryWeighted_mem_compactSkewCore {S : WeightedFlagComplex V n}
    (hlf : S.graph.IsLocallyFinite) {k : ℕ} (hk : k < n)
    {f : WeightedL2Cochain S k (Nat.le_of_lt hk)}
    (hf : f ∈ compactSkewCore S k (Nat.le_of_lt hk)) :
    coboundaryWeighted S k hk hlf.hasFiniteUpDegrees f hf ∈
      compactSkewCore S (k + 1) (Nat.succ_le_of_lt hk) := by
  rw [mem_compactSkewCore_iff, toCochain_coboundaryWeighted]
  exact finite_support_coboundary_of_isLocallyFinite hlf hf

@[simp] theorem coboundaryWeighted_zero (S : WeightedFlagComplex V n) (k : ℕ) (hk : k < n)
    (hdeg : S.HasFiniteUpDegrees) :
    coboundaryWeighted S k hk hdeg 0 (compactSkewCore S k (Nat.le_of_lt hk)).zero_mem = 0 := by
  apply WeightedL2Cochain.toCochain_injective; ext x; simp [coboundary_def]

theorem coboundaryWeighted_add (S : WeightedFlagComplex V n) (k : ℕ) (hk : k < n)
    (hdeg : S.HasFiniteUpDegrees) {f g : WeightedL2Cochain S k (Nat.le_of_lt hk)}
    (hf : f ∈ compactSkewCore S k _) (hg : g ∈ compactSkewCore S k _) :
    coboundaryWeighted S k hk hdeg (f + g) ((compactSkewCore S k _).add_mem hf hg) =
      coboundaryWeighted S k hk hdeg f hf + coboundaryWeighted S k hk hdeg g hg := by
  apply WeightedL2Cochain.toCochain_injective; ext x
  simp [coboundary_def, mul_add, Finset.sum_add_distrib]

theorem coboundaryWeighted_smul (S : WeightedFlagComplex V n) (k : ℕ) (hk : k < n)
    (hdeg : S.HasFiniteUpDegrees) (c : ℂ) {f : WeightedL2Cochain S k (Nat.le_of_lt hk)}
    (hf : f ∈ compactSkewCore S k _) :
    coboundaryWeighted S k hk hdeg (c • f) ((compactSkewCore S k _).smul_mem c hf) =
      c • coboundaryWeighted S k hk hdeg f hf := by
  apply WeightedL2Cochain.toCochain_injective; ext x
  simp only [WeightedL2Cochain.toCochain_smul, toCochain_coboundaryWeighted, coboundary_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Weighted coboundary on `compactSkewCore S k` as a linear map. -/
def coboundaryCoreLM (S : WeightedFlagComplex V n) (k : ℕ) (hk : k < n)
    (hdeg : S.HasFiniteUpDegrees) : compactSkewCore S k (Nat.le_of_lt hk) →ₗ[ℂ]
      WeightedL2Cochain S (k + 1) (Nat.succ_le_of_lt hk) where
  toFun f := coboundaryWeighted S k hk hdeg f.1 f.2
  map_add' f g := coboundaryWeighted_add S k hk hdeg f.2 g.2
  map_smul' c f := coboundaryWeighted_smul S k hk hdeg c f.2

/-- Unconditional weighted codifferential `δ^{k+1}` on `compactSkewCore S (k + 1)`. -/
def codifferentialWeighted (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) {hk1 : k + 1 ≤ n}
    (f : WeightedL2Cochain S (k + 1) hk1) (hf : f ∈ compactSkewCore S (k + 1) hk1) :
    WeightedL2Cochain S k hk :=
  weightedL2OfCompact S hk (codifferential S k f.toCochain)
    (isSkewCochain_codifferential (isSkewCochain_toCochain f)) (finite_support_codifferential hf)

@[simp] theorem toCochain_codifferentialWeighted (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) {hk1 : k + 1 ≤ n} (f : WeightedL2Cochain S (k + 1) hk1)
    (hf : f ∈ compactSkewCore S (k + 1) hk1) :
    (codifferentialWeighted S k hk f hf).toCochain = codifferential S k f.toCochain :=
  toCochain_weightedL2OfCompact S hk _ _ _

theorem codifferentialWeighted_mem_compactSkewCore (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) {hk1 : k + 1 ≤ n} (f : WeightedL2Cochain S (k + 1) hk1)
    (hf : f ∈ compactSkewCore S (k + 1) hk1) :
    codifferentialWeighted S k hk f hf ∈ compactSkewCore S k hk :=
  weightedL2OfCompact_mem_compactSkewCore S hk _ _ _

@[simp] theorem codifferentialWeighted_zero (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hk1 : k + 1 ≤ n) : codifferentialWeighted S k hk (0 : WeightedL2Cochain S (k + 1) hk1)
      (compactSkewCore S (k + 1) hk1).zero_mem = 0 := by
  apply WeightedL2Cochain.toCochain_injective; ext x; simp [codifferential_def]

theorem codifferentialWeighted_add (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    {hk1 : k + 1 ≤ n} {f g : WeightedL2Cochain S (k + 1) hk1}
    (hf : f ∈ compactSkewCore S (k + 1) hk1) (hg : g ∈ compactSkewCore S (k + 1) hk1) :
    codifferentialWeighted S k hk (f + g) ((compactSkewCore S (k + 1) hk1).add_mem hf hg) =
      codifferentialWeighted S k hk f hf + codifferentialWeighted S k hk g hg := by
  apply WeightedL2Cochain.toCochain_injective; ext x
  simp only [WeightedL2Cochain.toCochain_add, toCochain_codifferentialWeighted,
    codifferential_def, mul_add]
  rw [← mul_add, ← (summable_codifferential_term hf x).tsum_add
    (summable_codifferential_term hg x)]

theorem codifferentialWeighted_smul (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    {hk1 : k + 1 ≤ n} (c : ℂ) {f : WeightedL2Cochain S (k + 1) hk1}
    (hf : f ∈ compactSkewCore S (k + 1) hk1) :
    codifferentialWeighted S k hk (c • f) ((compactSkewCore S (k + 1) hk1).smul_mem c hf) =
      c • codifferentialWeighted S k hk f hf := by
  apply WeightedL2Cochain.toCochain_injective; ext x
  simp only [WeightedL2Cochain.toCochain_smul, toCochain_codifferentialWeighted,
    codifferential_def]
  have hmul : ∀ z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
      (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) * (c * f.toCochain (x.insertAt 0 z.1 z.2)) =
        c * ((S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
          f.toCochain (x.insertAt 0 z.1 z.2)) := fun _ ↦ by ring
  simp_rw [hmul, tsum_mul_left]; ring

/-- Weighted codifferential on `compactSkewCore S (k + 1)` as a linear map. -/
def codiffCoreLM (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) {hk1 : k + 1 ≤ n} :
    compactSkewCore S (k + 1) hk1 →ₗ[ℂ] WeightedL2Cochain S k hk where
  toFun f := codifferentialWeighted S k hk f.1 f.2
  map_add' f g := codifferentialWeighted_add S k hk f.2 g.2
  map_smul' c f := codifferentialWeighted_smul S k hk c f.2

/-- Pointwise down-Laplacian block `\mathbf{L}_k^- = d^k \delta^k` (`\delta^0 = 0`). -/
def downBlockFun (S : WeightedFlagComplex V n) (k : ℕ)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ) : OrderedClique S.graph.toSimpleGraph k → ℂ :=
  match k with | 0 => 0 | k' + 1 => coboundary S.graph.toSimpleGraph k' (codifferential S k' f)

/-- Pointwise up-Laplacian block `\mathbf{L}_k^+ = \delta^{k+1} d^{k+1}` (`d^{n+1} = 0`). -/
def upBlockFun (S : WeightedFlagComplex V n) (k : ℕ)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ) : OrderedClique S.graph.toSimpleGraph k → ℂ :=
  if k < n then codifferential S k (coboundary S.graph.toSimpleGraph k f) else 0

/-- Pointwise Hodge Laplacian block `\Delta_k = \mathbf{L}_k^- + \mathbf{L}_k^+`. -/
def hodgeBlockFun (S : WeightedFlagComplex V n) (k : ℕ)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ) : OrderedClique S.graph.toSimpleGraph k → ℂ :=
  downBlockFun S k f + upBlockFun S k f

theorem downBlockFun_def (S : WeightedFlagComplex V n) (k : ℕ)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ) : downBlockFun S k f = match k with
      | 0 => 0 | k' + 1 => coboundary S.graph.toSimpleGraph k' (codifferential S k' f) := rfl

theorem upBlockFun_def (S : WeightedFlagComplex V n) (k : ℕ)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ) : upBlockFun S k f =
      if k < n then codifferential S k (coboundary S.graph.toSimpleGraph k f) else 0 := rfl

theorem hodgeBlockFun_def (S : WeightedFlagComplex V n) (k : ℕ)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ) :
    hodgeBlockFun S k f = downBlockFun S k f + upBlockFun S k f := rfl

/-- Total coboundary `d(f_0, \dots, f_n) = (0, d^1 f_0, \dots, d^n f_{n-1})`. -/
def dTotal (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees) :
    compactTotalCore S →ₗ[ℂ] TotalWeightedCochain S where
  toFun f := WithLp.toLp 2 <| Fin.cases
    (motive := fun k : Fin (n + 1) ↦ WeightedL2Cochain S k.1 (Nat.le_of_lt_succ k.2))
    0 (fun j : Fin n ↦ coboundaryWeighted S j.1 j.2 hdeg (f.1 j.castSucc) (f.2 j.castSucc))
  map_add' f g := PiLp.ext fun k ↦ Fin.cases (by rw [PiLp.add_apply]; exact (add_zero _).symm)
    (fun j ↦ by
      simp only [PiLp.add_apply, Fin.cases_succ, Submodule.coe_add]
      exact coboundaryWeighted_add S j.1 j.2 hdeg (f.2 j.castSucc) (g.2 j.castSucc)) k
  map_smul' c f := PiLp.ext fun k ↦ Fin.cases (by rw [PiLp.smul_apply]; exact (smul_zero _).symm)
    (fun j ↦ by
      simp only [PiLp.smul_apply, Fin.cases_succ, SetLike.val_smul, RingHom.id_apply]
      exact coboundaryWeighted_smul S j.1 j.2 hdeg c (f.2 j.castSucc)) k

@[simp] theorem dTotal_apply_zero (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (f : compactTotalCore S) : (dTotal S hdeg f) 0 = 0 := rfl

@[simp] theorem dTotal_apply_succ (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (f : compactTotalCore S) (j : Fin n) : (dTotal S hdeg f) j.succ =
      coboundaryWeighted S j.1 j.2 hdeg (f.1 j.castSucc) (f.2 j.castSucc) := rfl

theorem dTotal_mem_compactTotalCore {S : WeightedFlagComplex V n}
    (hlf : S.graph.IsLocallyFinite) (f : compactTotalCore S) :
    dTotal S hlf.hasFiniteUpDegrees f ∈ compactTotalCore S := fun k ↦
  Fin.cases (compactSkewCore S 0 (Nat.zero_le n)).zero_mem
    (fun j ↦ coboundaryWeighted_mem_compactSkewCore hlf j.2 (f.2 j.castSucc)) k

/-- Total codifferential `\delta(f_0, \dots, f_n) = (\delta^1 f_1, \dots, \delta^n f_n, 0)`. -/
def δTotal (S : WeightedFlagComplex V n) : compactTotalCore S →ₗ[ℂ] compactTotalCore S where
  toFun f := ⟨WithLp.toLp 2 <| Fin.lastCases
    (motive := fun k : Fin (n + 1) ↦ WeightedL2Cochain S k.1 (Nat.le_of_lt_succ k.2))
    0 (fun j : Fin n ↦ codifferentialWeighted S j.1 (Nat.le_of_lt j.2) (f.1 j.succ) (f.2 j.succ)),
    fun k ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · rw [PiLp.toLp_apply, Fin.lastCases_last]; exact (compactSkewCore S n le_rfl).zero_mem
      · rw [PiLp.toLp_apply, Fin.lastCases_castSucc]
        exact codifferentialWeighted_mem_compactSkewCore _ _ _ _ _⟩
  map_add' f g := Subtype.ext <| PiLp.ext fun k ↦ Fin.lastCases (by simp) (fun j ↦ by
    simp only [Submodule.coe_add, PiLp.add_apply, Fin.lastCases_castSucc]
    exact codifferentialWeighted_add S j.1 (Nat.le_of_lt j.2) (f.2 j.succ) (g.2 j.succ)) k
  map_smul' c f := Subtype.ext <| PiLp.ext fun k ↦ Fin.lastCases (by simp) (fun j ↦ by
    simp only [SetLike.val_smul, PiLp.smul_apply, RingHom.id_apply, Fin.lastCases_castSucc]
    exact codifferentialWeighted_smul S j.1 (Nat.le_of_lt j.2) c (f.2 j.succ)) k

@[simp] theorem δTotal_apply_last (S : WeightedFlagComplex V n) (f : compactTotalCore S) :
    (δTotal S f : TotalWeightedCochain S) (Fin.last n) = 0 := by simp [δTotal]

@[simp] theorem δTotal_apply_castSucc (S : WeightedFlagComplex V n) (f : compactTotalCore S)
    (j : Fin n) : (δTotal S f : TotalWeightedCochain S) j.castSucc =
      codifferentialWeighted S j.1 (Nat.le_of_lt j.2) (f.1 j.succ) (f.2 j.succ) := by
  simp [δTotal]

/-- Gauss–Bonnet operator `\mathcal{D} = d + \delta` on `compactTotalCore S`. -/
def gaussBonnetTotal (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees) :
    compactTotalCore S →ₗ[ℂ] TotalWeightedCochain S :=
  dTotal S hdeg + (compactTotalCore S).subtype.comp (δTotal S)

theorem gaussBonnetTotal_apply (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (f : compactTotalCore S) :
    gaussBonnetTotal S hdeg f = dTotal S hdeg f + (δTotal S f : TotalWeightedCochain S) := rfl

theorem gaussBonnetTotal_mem_compactTotalCore {S : WeightedFlagComplex V n}
    (hlf : S.graph.IsLocallyFinite) (f : compactTotalCore S) :
    gaussBonnetTotal S hlf.hasFiniteUpDegrees f ∈ compactTotalCore S :=
  (compactTotalCore S).add_mem (dTotal_mem_compactTotalCore hlf f) (δTotal S f).2

/-- Gauss–Bonnet operator `\mathcal{D}` as a partial linear map on `TotalWeightedCochain S`. -/
def gaussBonnetTotalOp (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees) :
    TotalWeightedCochain S →ₗ.[ℂ] TotalWeightedCochain S :=
  ⟨compactTotalCore S, gaussBonnetTotal S hdeg⟩

@[simp] theorem gaussBonnetTotalOp_domain (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) : (gaussBonnetTotalOp S hdeg).domain = compactTotalCore S := rfl

end WeightedOperators

/-! ### 3. Locally finite block operators and `L = \mathcal{D}^2 = \bigoplus \Delta_k` -/

noncomputable section LocalBlockOperators

variable {V : Type*} {n : ℕ}

/-- Linear map on `compactSkewCore` representing `\mathbf{L}_k^-`. -/
def downBlockCoreLM (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) : compactSkewCore S k hk →ₗ[ℂ] WeightedL2Cochain S k hk :=
  match k with
  | 0 => 0
  | k' + 1 => (coboundaryCoreLM S k' hk hlf.hasFiniteUpDegrees).comp
      ((codiffCoreLM S k' (Nat.le_of_succ_le hk) (hk1 := hk)).codRestrict
        (compactSkewCore S k' (Nat.le_of_succ_le hk))
        fun f ↦ codifferentialWeighted_mem_compactSkewCore S k' _ f.1 f.2)

/-- Down-Laplacian block `\mathbf{L}_k^- = d^k \delta^k` on `compactSkewCore S k hk`. -/
def downBlockOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) : WeightedL2Cochain S k hk →ₗ.[ℂ] WeightedL2Cochain S k hk :=
  ⟨compactSkewCore S k hk, downBlockCoreLM S k hk hlf⟩

@[simp] theorem downBlockOp_domain (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) : (downBlockOp S k hk hlf).domain = compactSkewCore S k hk :=
  rfl

@[simp] theorem toCochain_downBlockOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) (f : (downBlockOp S k hk hlf).domain) :
    (downBlockOp S k hk hlf f).toCochain = downBlockFun S k f.1.toCochain := by
  cases k with
  | zero => change (0 : WeightedL2Cochain S 0 hk).toCochain = _; ext x; simp [downBlockFun_def]
  | succ k' =>
    let hf : f.1 ∈ compactSkewCore S (k' + 1) hk := f.2
    have h : (downBlockOp S (k' + 1) hk hlf f).toCochain =
        (coboundaryWeighted S k' hk hlf.hasFiniteUpDegrees
          (codifferentialWeighted S k' (Nat.le_of_succ_le hk) f.1 hf)
          (codifferentialWeighted_mem_compactSkewCore S k' _ f.1 hf)).toCochain := rfl
    rw [h, toCochain_coboundaryWeighted, toCochain_codifferentialWeighted]; rfl

/-- Linear map on `compactSkewCore` representing `\mathbf{L}_k^+`. -/
def upBlockCoreLM (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) : compactSkewCore S k hk →ₗ[ℂ] WeightedL2Cochain S k hk :=
  if hlt : k < n then
    (codiffCoreLM S k hk (hk1 := Nat.succ_le_of_lt hlt)).comp
      ((coboundaryCoreLM S k hlt hlf.hasFiniteUpDegrees).codRestrict
        (compactSkewCore S (k + 1) (Nat.succ_le_of_lt hlt))
        fun f ↦ coboundaryWeighted_mem_compactSkewCore hlf hlt f.2)
  else 0

/-- Up-Laplacian block `\mathbf{L}_k^+ = \delta^{k+1} d^{k+1}` on `compactSkewCore S k hk`. -/
def upBlockOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) : WeightedL2Cochain S k hk →ₗ.[ℂ] WeightedL2Cochain S k hk :=
  ⟨compactSkewCore S k hk, upBlockCoreLM S k hk hlf⟩

@[simp] theorem upBlockOp_domain (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) : (upBlockOp S k hk hlf).domain = compactSkewCore S k hk :=
  rfl

@[simp] theorem toCochain_upBlockOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) (f : (upBlockOp S k hk hlf).domain) :
    (upBlockOp S k hk hlf f).toCochain = upBlockFun S k f.1.toCochain := by
  change (upBlockCoreLM S k hk hlf ⟨f.1, f.2⟩).toCochain = upBlockFun S k f.1.toCochain
  by_cases hlt : k < n
  · simp only [upBlockCoreLM, hlt, ↓reduceDIte, LinearMap.comp_apply, LinearMap.codRestrict_apply,
      codiffCoreLM, coboundaryCoreLM, LinearMap.coe_mk, AddHom.coe_mk,
      toCochain_codifferentialWeighted, toCochain_coboundaryWeighted, upBlockFun_def, ↓reduceIte]
  · simp only [upBlockCoreLM, hlt, ↓reduceDIte, LinearMap.zero_apply, upBlockFun_def, ↓reduceIte]
    ext x; simp

/-- Hodge Laplacian block `\Delta_k = \mathbf{L}_k^- + \mathbf{L}_k^+` on `compactSkewCore`. -/
def hodgeBlockOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) : WeightedL2Cochain S k hk →ₗ.[ℂ] WeightedL2Cochain S k hk :=
  ⟨compactSkewCore S k hk, downBlockCoreLM S k hk hlf + upBlockCoreLM S k hk hlf⟩

@[simp] theorem hodgeBlockOp_domain (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (hodgeBlockOp S k hk hlf).domain = compactSkewCore S k hk := rfl

theorem hodgeBlockOp_eq_add (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    hodgeBlockOp S k hk hlf = downBlockOp S k hk hlf + upBlockOp S k hk hlf :=
  LinearPMap.ext (by simp [LinearPMap.add_domain]) fun _ _ _ ↦ rfl

@[simp] theorem toCochain_hodgeBlockOp (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) (f : (hodgeBlockOp S k hk hlf).domain) :
    (hodgeBlockOp S k hk hlf f).toCochain = hodgeBlockFun S k f.1.toCochain := by
  have h : hodgeBlockOp S k hk hlf f =
      downBlockOp S k hk hlf ⟨f.1, f.2⟩ + upBlockOp S k hk hlf ⟨f.1, f.2⟩ := rfl
  rw [h]; ext x; rw [WeightedL2Cochain.toCochain_add, toCochain_downBlockOp, toCochain_upBlockOp]
  rfl

/-- Total Hodge Laplacian `L = \bigoplus_{k=0}^n \Delta_k` on `compactTotalCore S`. -/
def hodgeTotalOp (S : WeightedFlagComplex V n) (hlf : S.graph.IsLocallyFinite) :
    TotalWeightedCochain S →ₗ.[ℂ] TotalWeightedCochain S :=
  ⟨compactTotalCore S,
    { toFun := fun f ↦ WithLp.toLp 2 fun k : Fin (n + 1) ↦
        hodgeBlockOp S k.1 (Nat.le_of_lt_succ k.2) hlf ⟨f.1 k, f.2 k⟩
      map_add' := fun f g ↦ PiLp.ext fun k ↦
        (hodgeBlockOp S k.1 (Nat.le_of_lt_succ k.2) hlf).map_add ⟨f.1 k, f.2 k⟩ ⟨g.1 k, g.2 k⟩
      map_smul' := fun c f ↦ PiLp.ext fun k ↦
        (hodgeBlockOp S k.1 (Nat.le_of_lt_succ k.2) hlf).map_smul c ⟨f.1 k, f.2 k⟩ }⟩

@[simp] theorem hodgeTotalOp_domain (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite) : (hodgeTotalOp S hlf).domain = compactTotalCore S := rfl

@[simp] theorem hodgeTotalOp_apply_coord (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite) (f : (hodgeTotalOp S hlf).domain) (k : Fin (n + 1)) :
    (hodgeTotalOp S hlf f) k = hodgeBlockOp S k.1 (Nat.le_of_lt_succ k.2) hlf ⟨f.1 k, f.2 k⟩ :=
  rfl

private theorem dTotal_comp_dTotal {S : WeightedFlagComplex V n}
    (hlf : S.graph.IsLocallyFinite) (u : compactTotalCore S) :
    dTotal S hlf.hasFiniteUpDegrees ⟨dTotal S hlf.hasFiniteUpDegrees u,
      dTotal_mem_compactTotalCore hlf u⟩ = 0 := by
  refine PiLp.ext fun k ↦ Fin.cases rfl (fun j ↦ ?_) k
  rcases n with _ | n'
  · exact Fin.elim0 j
  · refine Fin.cases ?_ (fun m ↦ ?_) j
    · apply WeightedL2Cochain.toCochain_injective
      have h0 : (dTotal S hlf.hasFiniteUpDegrees u) (0 : Fin (n' + 1)).castSucc = 0 :=
        dTotal_apply_zero S hlf.hasFiniteUpDegrees u
      rw [dTotal_apply_succ, toCochain_coboundaryWeighted, h0]
      ext x
      rw [coboundary_def]
      simp only [WeightedL2Cochain.toCochain_zero, mul_zero, Finset.sum_const_zero]
      exact (WeightedL2Cochain.toCochain_zero x).symm
    · apply WeightedL2Cochain.toCochain_injective
      have hm : (dTotal S hlf.hasFiniteUpDegrees u) m.succ.castSucc =
          coboundaryWeighted S m.1 m.castSucc.2 hlf.hasFiniteUpDegrees
            (u.1 m.castSucc.castSucc) (u.2 m.castSucc.castSucc) :=
        dTotal_apply_succ S hlf.hasFiniteUpDegrees u m.castSucc
      rw [dTotal_apply_succ, toCochain_coboundaryWeighted, hm, toCochain_coboundaryWeighted]
      have hval : m.succ.1 = m.1 + 1 := Fin.val_succ m
      have hcomp : coboundary S.graph.toSimpleGraph m.succ.1
          (coboundary S.graph.toSimpleGraph m.1 (u.1 m.castSucc.castSucc).toCochain) =
          hval ▸ coboundary S.graph.toSimpleGraph (m.1 + 1)
            (coboundary S.graph.toSimpleGraph m.1 (u.1 m.castSucc.castSucc).toCochain) := by
        cases hval; rfl
      rw [hcomp, coboundary_comp_coboundary]
      cases hval
      ext x; simp

private theorem δTotal_comp_δTotal (S : WeightedFlagComplex V n) (u : compactTotalCore S) :
    (δTotal S (δTotal S u) : TotalWeightedCochain S) = 0 := by
  refine PiLp.ext fun k ↦ Fin.lastCases (by simp) (fun j ↦ ?_) k
  rw [δTotal_apply_castSucc]
  rcases n with _ | n'
  · exact Fin.elim0 j
  · refine Fin.lastCases ?_ (fun m ↦ ?_) j
    · apply WeightedL2Cochain.toCochain_injective
      have hlast : (δTotal S u : TotalWeightedCochain S) (Fin.last n').succ = 0 :=
        δTotal_apply_last S u
      rw [toCochain_codifferentialWeighted, hlast]
      ext x
      change codifferential S (Fin.last n').1
          (0 : WeightedL2Cochain S (Fin.last n').succ.1 _).toCochain x =
        (0 : WeightedL2Cochain S (Fin.last n').castSucc.1 _).toCochain x
      simp [codifferential_def]
    · apply WeightedL2Cochain.toCochain_injective
      let hum : u.1 m.succ.succ ∈ compactSkewCore S (m.succ.1 + 1) m.succ.2 := u.2 m.succ.succ
      have hnext : (δTotal S u : TotalWeightedCochain S) m.castSucc.succ =
          codifferentialWeighted S m.succ.1 (Nat.le_of_lt m.succ.2) (u.1 m.succ.succ) hum :=
        δTotal_apply_castSucc S u m.succ
      have hc1 : (codifferentialWeighted S m.castSucc.1 (Nat.le_of_lt m.castSucc.2)
          ((δTotal S u : TotalWeightedCochain S) m.castSucc.succ)
          ((δTotal S u).2 m.castSucc.succ)).toCochain =
          codifferential S m.castSucc.1
            ((δTotal S u : TotalWeightedCochain S) m.castSucc.succ).toCochain :=
        toCochain_codifferentialWeighted S m.castSucc.1 _ _ _
      have hc2 : (codifferentialWeighted S m.succ.1 (Nat.le_of_lt m.succ.2)
          (u.1 m.succ.succ) hum).toCochain =
          codifferential S m.succ.1 (u.1 m.succ.succ).toCochain :=
        toCochain_codifferentialWeighted S m.succ.1 _ _ _
      rw [hc1, hnext, hc2]
      have h0 : codifferential S m.castSucc.1
          (codifferential S m.succ.1 (u.1 m.succ.succ).toCochain) = 0 :=
        codifferential_comp_codifferential (Nat.le_of_lt m.succ.2)
          (isSkewCochain_toCochain _) (mem_compactSkewCore_iff.mp hum)
      rw [h0]; ext x
      change (0 : ℂ) = (0 : WeightedL2Cochain S m.castSucc.castSucc.1 _).toCochain x
      simp

private theorem dTotal_comp_δTotal_eq_down (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite) (u : compactTotalCore S) (k : Fin (n + 1)) :
    (dTotal S hlf.hasFiniteUpDegrees (δTotal S u)) k =
      downBlockOp S k.1 (Nat.le_of_lt_succ k.2) hlf ⟨u.1 k, u.2 k⟩ := by
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · apply WeightedL2Cochain.toCochain_injective; rw [dTotal_apply_zero, toCochain_downBlockOp]
    change (0 : WeightedL2Cochain S 0 (Nat.zero_le n)).toCochain = _
    ext x; simp [downBlockFun_def]
  · apply WeightedL2Cochain.toCochain_injective
    rw [dTotal_apply_succ, toCochain_coboundaryWeighted, δTotal_apply_castSucc,
      toCochain_codifferentialWeighted, toCochain_downBlockOp]; rfl

private theorem δTotal_comp_dTotal_eq_up (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite) (u : compactTotalCore S) (k : Fin (n + 1)) :
    (δTotal S ⟨dTotal S hlf.hasFiniteUpDegrees u,
        dTotal_mem_compactTotalCore hlf u⟩ : TotalWeightedCochain S) k =
      upBlockOp S k.1 (Nat.le_of_lt_succ k.2) hlf ⟨u.1 k, u.2 k⟩ := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · apply WeightedL2Cochain.toCochain_injective
    rw [δTotal_apply_last, toCochain_upBlockOp, upBlockFun_def]
    change (0 : WeightedL2Cochain S n le_rfl).toCochain = _
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte]; ext x; simp
  · apply WeightedL2Cochain.toCochain_injective
    let du : compactTotalCore S :=
      ⟨dTotal S hlf.hasFiniteUpDegrees u, dTotal_mem_compactTotalCore hlf u⟩
    have hc1 : (δTotal S du : TotalWeightedCochain S) j.castSucc =
        codifferentialWeighted S j.1 (Nat.le_of_lt j.2) (du.1 j.succ) (du.2 j.succ) :=
      δTotal_apply_castSucc S du j
    have hc1' : (codifferentialWeighted S j.1 (Nat.le_of_lt j.2)
        (du.1 j.succ) (du.2 j.succ)).toCochain =
        codifferential S j.1 (du.1 j.succ).toCochain :=
      toCochain_codifferentialWeighted S j.1 _ _ _
    have hc2 : du.1 j.succ =
        coboundaryWeighted S j.1 j.2 hlf.hasFiniteUpDegrees (u.1 j.castSucc) (u.2 j.castSucc) :=
      dTotal_apply_succ S hlf.hasFiniteUpDegrees u j
    have hc2' : (coboundaryWeighted S j.1 j.2 hlf.hasFiniteUpDegrees
        (u.1 j.castSucc) (u.2 j.castSucc)).toCochain =
        coboundary S.graph.toSimpleGraph j.1 (u.1 j.castSucc).toCochain :=
      toCochain_coboundaryWeighted S j.1 _ _ _ _
    rw [hc1, hc1', hc2, hc2', toCochain_upBlockOp, upBlockFun_def]
    simp [j.2]

/-- **Equation (`eq:2-4-1`)**: on `compactTotalCore S` under `IsLocallyFinite`, the Hodge
Laplacian `L = \bigoplus_k \Delta_k` coincides with `\mathcal{D}^2`. -/
theorem hodgeTotalOp_eq_gaussBonnet_sq (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite) : hodgeTotalOp S hlf =
      (gaussBonnetTotalOp S hlf.hasFiniteUpDegrees).comp
        (gaussBonnetTotalOp S hlf.hasFiniteUpDegrees)
        (gaussBonnetTotal_mem_compactTotalCore hlf) := by
  refine LinearPMap.ext rfl fun u hu _ ↦ ?_
  let u₀ : compactTotalCore S := ⟨u, hu⟩
  let du : compactTotalCore S :=
    ⟨dTotal S hlf.hasFiniteUpDegrees u₀, dTotal_mem_compactTotalCore hlf u₀⟩
  have hsplit : (⟨gaussBonnetTotal S hlf.hasFiniteUpDegrees u₀,
      gaussBonnetTotal_mem_compactTotalCore hlf u₀⟩ : compactTotalCore S) = du + δTotal S u₀ :=
    Subtype.ext rfl
  change hodgeTotalOp S hlf ⟨u, hu⟩ =
    gaussBonnetTotal S hlf.hasFiniteUpDegrees ⟨gaussBonnetTotal S hlf.hasFiniteUpDegrees u₀,
      gaussBonnetTotal_mem_compactTotalCore hlf u₀⟩
  rw [hsplit, map_add, gaussBonnetTotal_apply, gaussBonnetTotal_apply,
    dTotal_comp_dTotal hlf u₀, δTotal_comp_δTotal S u₀, zero_add, add_zero]
  refine PiLp.ext fun k ↦ ?_
  have h1 := dTotal_comp_δTotal_eq_down S hlf u₀ k
  have h2 := δTotal_comp_dTotal_eq_up S hlf u₀ k
  rw [PiLp.add_apply]
  change downBlockOp S k.1 (Nat.le_of_lt_succ k.2) hlf ⟨u₀.1 k, u₀.2 k⟩ +
      upBlockOp S k.1 (Nat.le_of_lt_succ k.2) hlf ⟨u₀.1 k, u₀.2 k⟩ =
    (δTotal S du : TotalWeightedCochain S) k + (dTotal S hlf.hasFiniteUpDegrees (δTotal S u₀)) k
  exact (congrArg₂ (· + ·) h1.symm h2.symm).trans (add_comm _ _)

end LocalBlockOperators

/-! ### 4. Local coordinate formulas for the block Laplacians (Proposition `rmk:2-4-1`) -/

noncomputable section LocalCoordinateFormulas

variable {V : Type*} {n : ℕ}

theorem summable_downBlockFun_term (S : WeightedFlagComplex V n) (k : ℕ)
    {f : OrderedClique S.graph.toSimpleGraph (k + 1) → ℂ} (hfsupp : (Function.support f).Finite)
    (x : OrderedClique S.graph.toSimpleGraph (k + 1)) (i : Fin (k + 2)) :
    Summable fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph (x.face i) } ↦
      (S.weightOnClique ((x.face i).insertAt 0 z.1 z.2) : ℂ) *
        f ((x.face i).insertAt 0 z.1 z.2) :=
  summable_codifferential_term hfsupp (x.face i)

@[simp] theorem downBlockFun_zero (S : WeightedFlagComplex V n)
    (f : OrderedClique S.graph.toSimpleGraph 0 → ℂ) : downBlockFun S 0 f = 0 := rfl

/-- **Proposition (`rmk:2-4-1`)**, down-Laplacian local coordinate formula for `k + 1`. -/
theorem downBlockFun_eq (S : WeightedFlagComplex V n) (k : ℕ)
    (f : OrderedClique S.graph.toSimpleGraph (k + 1) → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph (k + 1)) : downBlockFun S (k + 1) f x =
      ∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * (((S.weightOnClique (x.face i))⁻¹ : ℂ) *
        ∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph (x.face i) },
          (S.weightOnClique ((x.face i).insertAt 0 z.1 z.2) : ℂ) *
            f ((x.face i).insertAt 0 z.1 z.2)) := rfl

theorem upBlockFun_of_not_lt (S : WeightedFlagComplex V n) {k : ℕ} (hk : ¬ k < n)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ) : upBlockFun S k f = 0 := by
  simp [upBlockFun_def, hk]

@[simp] theorem upBlockFun_top (S : WeightedFlagComplex V n)
    (f : OrderedClique S.graph.toSimpleGraph n → ℂ) : upBlockFun S n f = 0 :=
  upBlockFun_of_not_lt S (lt_irrefl n) f

/-- Identifying `(x.insertAt 0 z hz).face i.succ` with `(x.face i).insertAt 0 z ...`. -/
theorem orderedClique_insertAt_zero_face_succ {G : SimpleGraph V} {k : ℕ}
    (x : OrderedClique G (k + 1)) (z : V) (hz : z ∈ commonNeighbors G x) (i : Fin (k + 2)) :
    (x.insertAt 0 z hz).face i.succ =
      (x.face i).insertAt 0 z (fun a ↦ mem_commonNeighbors_iff.mp hz (i.succAbove a)) := by
  ext a; refine Fin.cases ?_ (fun b ↦ ?_) a
  · have h1 := x.insertAt_apply_same 0 z hz
    have h2 := (x.face i).insertAt_apply_same 0 z
      (fun a ↦ mem_commonNeighbors_iff.mp hz (i.succAbove a))
    rw [OrderedClique.face_apply, Fin.succ_succAbove_zero, h1, h2]
  · have h1 := x.insertAt_apply_succAbove 0 z hz (i.succAbove b)
    have h2 := (x.face i).insertAt_apply_succAbove 0 z
      (fun a ↦ mem_commonNeighbors_iff.mp hz (i.succAbove a)) b
    simp only [Fin.succAbove_zero] at h1 h2
    rw [OrderedClique.face_apply, Fin.succ_succAbove_succ, h1, h2]; rfl

/-- Under `HasFiniteUpDegrees`, the local coordinate series of `upBlockFun` is summable for any
finitely supported cochain `f`. -/
theorem summable_upBlockFun_term {S : WeightedFlagComplex V n} {k : ℕ} (hk : k < n)
    (hdeg : S.HasFiniteUpDegrees) {f : OrderedClique S.graph.toSimpleGraph k → ℂ}
    (hfsupp : (Function.support f).Finite) (x : OrderedClique S.graph.toSimpleGraph k) :
    Summable fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
      (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
        (f x + ∑ i : Fin (k + 1), ((-1 : ℂ) ^ ((i : ℕ) + 1)) *
          f ((x.insertAt 0 z.1 z.2).face i.succ)) := by
  have hhead : Summable fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
      (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) * f x :=
    (Complex.ofRealCLM.summable (hdeg hk x)).mul_right (f x)
  have htail : ∀ i : Fin (k + 1),
      Summable fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
        (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
          (((-1 : ℂ) ^ ((i : ℕ) + 1)) * f ((x.insertAt 0 z.1 z.2).face i.succ)) := fun i ↦ by
    have hinj : Function.Injective
        (fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
          (x.insertAt 0 z.1 z.2).face i.succ) := fun _ _ h ↦ Subtype.ext <| by
      simpa only [OrderedClique.face_apply, Fin.succ_succAbove_zero,
        OrderedClique.insertAt_apply_same] using congr_arg (fun y ↦ y.1 0) h
    have hfin : (Function.support
        fun z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x } ↦
          (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
            (((-1 : ℂ) ^ ((i : ℕ) + 1)) * f ((x.insertAt 0 z.1 z.2).face i.succ))).Finite :=
      (hfsupp.preimage hinj.injOn).subset fun _ hz ↦
        right_ne_zero_of_mul (right_ne_zero_of_mul hz)
    exact summable_of_ne_finset_zero (s := hfin.toFinset) fun _ hz ↦ by
      by_contra hne; exact hz (hfin.mem_toFinset.mpr hne)
  exact (hhead.add (summable_sum (s := Finset.univ) fun i _ ↦ htail i)).congr fun z ↦ by
    simp only [mul_add, Finset.mul_sum]

/-- **Proposition (`rmk:2-4-1`)**, up-Laplacian local coordinate formula for `k < n`. -/
theorem upBlockFun_eq (S : WeightedFlagComplex V n) {k : ℕ} (hk : k < n)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ) (x : OrderedClique S.graph.toSimpleGraph k) :
    upBlockFun S k f x = ((S.weightOnClique x)⁻¹ : ℂ) *
      ∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
        (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
          (f x + ∑ i : Fin (k + 1), ((-1 : ℂ) ^ ((i : ℕ) + 1)) *
            f ((x.insertAt 0 z.1 z.2).face i.succ)) := by
  simp only [upBlockFun_def, hk, ↓reduceIte, codifferential_def]
  congr 1; refine tsum_congr fun z ↦ ?_; congr 1
  rw [coboundary_def, Fin.sum_univ_succ]; simp [OrderedClique.face_insertAt_self]

theorem upBlockFun_succ_eq (S : WeightedFlagComplex V n) {k : ℕ} (hk : k + 1 < n)
    (f : OrderedClique S.graph.toSimpleGraph (k + 1) → ℂ)
    (x : OrderedClique S.graph.toSimpleGraph (k + 1)) :
    upBlockFun S (k + 1) f x = ((S.weightOnClique x)⁻¹ : ℂ) *
      ∑' z : { z : V // z ∈ commonNeighbors S.graph.toSimpleGraph x },
        (S.weightOnClique (x.insertAt 0 z.1 z.2) : ℂ) *
          (f x + ∑ i : Fin (k + 2), ((-1 : ℂ) ^ ((i : ℕ) + 1)) *
            f ((x.face i).insertAt 0 z.1 (fun a ↦ z.2 (i.succAbove a)))) := by
  rw [upBlockFun_eq S hk f x]
  refine congr_arg _ (tsum_congr fun z ↦ congr_arg _ (congr_arg _ ?_))
  exact Finset.sum_congr rfl fun i _ ↦ by rw [orderedClique_insertAt_zero_face_succ]

end LocalCoordinateFormulas

/-! ### 5. Green's identity, operator symmetry, and closable forms (`prop:2-5-1`, `cor:3-1`) -/

noncomputable section GreensIdentityAndForms

variable {V : Type*} {n : ℕ}

/-- Degreewise Green's identity `\langle d^{k+1} u, v \rangle = \langle u, \delta^{k+1} v
\rangle` on `compactSkewCore`. -/
theorem inner_coboundaryWeighted_eq_codiffWeighted {S : WeightedFlagComplex V n} {k : ℕ}
    (hk : k < n) (hdeg : S.HasFiniteUpDegrees)
    {u : WeightedL2Cochain S k (Nat.le_of_lt hk)} (hu : u ∈ compactSkewCore S k (Nat.le_of_lt hk))
    {v : WeightedL2Cochain S (k + 1) (Nat.succ_le_of_lt hk)}
    (hv : v ∈ compactSkewCore S (k + 1) (Nat.succ_le_of_lt hk)) :
    ⟪coboundaryWeighted S k hk hdeg u hu, v⟫_ℂ =
      ⟪u, codifferentialWeighted S k (Nat.le_of_lt hk) v hv⟫_ℂ := by
  rw [weightedL2_inner_eq_tsum, weightedL2_inner_eq_tsum]
  simp_rw [toCochain_coboundaryWeighted, toCochain_codifferentialWeighted]
  exact tsum_inner_coboundary_eq_codifferential (Nat.le_of_lt hk) u.toCochain
    (isSkewCochain_toCochain v) hv

/-- **Proposition (`prop:2-5-1`)**: Green's identity `\langle d u, v \rangle_{\mathcal{H}} =
\langle u, \delta v \rangle_{\mathcal{H}}` on `compactTotalCore S`. -/
theorem inner_dTotal_eq_codiffTotal {S : WeightedFlagComplex V n}
    (hdeg : S.HasFiniteUpDegrees) (u v : compactTotalCore S) :
    ⟪dTotal S hdeg u, (v : TotalWeightedCochain S)⟫_ℂ =
      ⟪(u : TotalWeightedCochain S), (δTotal S v : TotalWeightedCochain S)⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hz₁ : (dTotal S hdeg u) 0 = 0 := rfl
  have hz₂ : (δTotal S v : TotalWeightedCochain S) (Fin.last n) = 0 := δTotal_apply_last S v
  rw [hz₁, hz₂, inner_zero_left, inner_zero_right, zero_add, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dTotal_apply_succ, δTotal_apply_castSucc]
  exact inner_coboundaryWeighted_eq_codiffWeighted j.2 hdeg (u.2 j.castSucc) (v.2 j.succ)

theorem inner_dTotal_δTotal_eq_zero {S : WeightedFlagComplex V n}
    (hdeg : S.HasFiniteUpDegrees) (u v : compactTotalCore S) :
    ⟪dTotal S hdeg u, (δTotal S v : TotalWeightedCochain S)⟫_ℂ = 0 := by
  rw [inner_dTotal_eq_codiffTotal hdeg u (δTotal S v), δTotal_comp_δTotal S v, inner_zero_right]

theorem norm_sq_gaussBonnetTotal {S : WeightedFlagComplex V n}
    (hdeg : S.HasFiniteUpDegrees) (u : compactTotalCore S) : ‖gaussBonnetTotal S hdeg u‖ ^ 2 =
      ‖dTotal S hdeg u‖ ^ 2 + ‖(δTotal S u : TotalWeightedCochain S)‖ ^ 2 := by
  rw [gaussBonnetTotal_apply, @norm_add_sq ℂ, inner_dTotal_δTotal_eq_zero hdeg u u,
    RCLike.zero_re]; ring

theorem gaussBonnetTotalOp_isFormalAdjoint (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) :
    (gaussBonnetTotalOp S hdeg).IsFormalAdjoint (gaussBonnetTotalOp S hdeg) := fun u v ↦ by
  change ⟪dTotal S hdeg u + (δTotal S u : TotalWeightedCochain S), (v : TotalWeightedCochain S)⟫_ℂ =
    ⟪(u : TotalWeightedCochain S), dTotal S hdeg v + (δTotal S v : TotalWeightedCochain S)⟫_ℂ
  rw [inner_add_left, inner_add_right, inner_dTotal_eq_codiffTotal hdeg u v,
    ← inner_conj_symm (u : TotalWeightedCochain S) (dTotal S hdeg v),
    inner_dTotal_eq_codiffTotal hdeg v u, inner_conj_symm, add_comm]

theorem downBlockOp_isFormalAdjoint (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (downBlockOp S k hk hlf).IsFormalAdjoint (downBlockOp S k hk hlf) := by
  cases k with
  | zero => intro u v; change ⟪(0 : WeightedL2Cochain S 0 hk), v.1⟫_ℂ = ⟪u.1, 0⟫_ℂ; simp
  | succ k' =>
    intro u v
    have hdu := codifferentialWeighted_mem_compactSkewCore S k' (Nat.le_of_succ_le hk) u.1 u.2
    have hdv := codifferentialWeighted_mem_compactSkewCore S k' (Nat.le_of_succ_le hk) v.1 v.2
    change ⟪coboundaryWeighted S k' hk hlf.hasFiniteUpDegrees
        (codifferentialWeighted S k' (Nat.le_of_succ_le hk) u.1 u.2) hdu, v.1⟫_ℂ =
      ⟪u.1, coboundaryWeighted S k' hk hlf.hasFiniteUpDegrees
        (codifferentialWeighted S k' (Nat.le_of_succ_le hk) v.1 v.2) hdv⟫_ℂ
    rw [inner_coboundaryWeighted_eq_codiffWeighted hk hlf.hasFiniteUpDegrees hdu v.2,
      ← inner_conj_symm u.1,
      inner_coboundaryWeighted_eq_codiffWeighted hk hlf.hasFiniteUpDegrees hdv u.2,
      inner_conj_symm]

theorem downBlockOp_isNonnegative (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) : (downBlockOp S k hk hlf).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; cases k with
  | zero => intro u; change 0 ≤ RCLike.re ⟪u.1, (0 : WeightedL2Cochain S 0 hk)⟫_ℂ; simp
  | succ k' =>
    intro u
    have hdu := codifferentialWeighted_mem_compactSkewCore S k' (Nat.le_of_succ_le hk) u.1 u.2
    change 0 ≤ RCLike.re ⟪u.1, coboundaryWeighted S k' hk hlf.hasFiniteUpDegrees
      (codifferentialWeighted S k' (Nat.le_of_succ_le hk) u.1 u.2) hdu⟫_ℂ
    rw [← inner_conj_symm, inner_coboundaryWeighted_eq_codiffWeighted hk
      hlf.hasFiniteUpDegrees hdu u.2, RCLike.conj_re, ← InnerProductSpace.norm_sq_eq_re_inner]
    exact sq_nonneg _

private theorem upBlockOp_apply_lt {S : WeightedFlagComplex V n} {k : ℕ} {hk : k ≤ n}
    {hlf : S.graph.IsLocallyFinite} (hlt : k < n) (w : (upBlockOp S k hk hlf).domain) :
    upBlockOp S k hk hlf w = codifferentialWeighted S k hk
      (coboundaryWeighted S k hlt hlf.hasFiniteUpDegrees w.1 w.2)
      (coboundaryWeighted_mem_compactSkewCore hlf hlt w.2) := by
  change upBlockCoreLM S k hk hlf ⟨w.1, w.2⟩ = _
  simp only [upBlockCoreLM, hlt, ↓reduceDIte, LinearMap.comp_apply, LinearMap.codRestrict_apply,
    codiffCoreLM, coboundaryCoreLM, LinearMap.coe_mk, AddHom.coe_mk]

theorem upBlockOp_isFormalAdjoint (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (upBlockOp S k hk hlf).IsFormalAdjoint (upBlockOp S k hk hlf) := by
  by_cases hlt : k < n
  · intro u v
    rw [upBlockOp_apply_lt hlt u, upBlockOp_apply_lt hlt v, ← inner_conj_symm _ v.1,
      ← inner_coboundaryWeighted_eq_codiffWeighted hlt hlf.hasFiniteUpDegrees v.2
        (coboundaryWeighted_mem_compactSkewCore hlf hlt u.2),
      inner_conj_symm, ← inner_coboundaryWeighted_eq_codiffWeighted hlt hlf.hasFiniteUpDegrees u.2
        (coboundaryWeighted_mem_compactSkewCore hlf hlt v.2)]
  · intro u v; change ⟪upBlockCoreLM S k hk hlf ⟨u.1, u.2⟩, v.1⟫_ℂ =
      ⟪u.1, upBlockCoreLM S k hk hlf ⟨v.1, v.2⟩⟫_ℂ; simp [upBlockCoreLM, hlt]

theorem upBlockOp_isNonnegative (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) : (upBlockOp S k hk hlf).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; by_cases hlt : k < n
  · intro u
    rw [upBlockOp_apply_lt hlt u, ← inner_coboundaryWeighted_eq_codiffWeighted hlt
      hlf.hasFiniteUpDegrees u.2 (coboundaryWeighted_mem_compactSkewCore hlf hlt u.2),
      ← InnerProductSpace.norm_sq_eq_re_inner]
    exact sq_nonneg _
  · intro u; change 0 ≤ RCLike.re ⟪u.1, upBlockCoreLM S k hk hlf ⟨u.1, u.2⟩⟫_ℂ
    simp [upBlockCoreLM, hlt]

theorem hodgeBlockOp_isFormalAdjoint (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) :
    (hodgeBlockOp S k hk hlf).IsFormalAdjoint (hodgeBlockOp S k hk hlf) := by
  rw [hodgeBlockOp_eq_add]
  exact (downBlockOp_isFormalAdjoint S k hk hlf).add (upBlockOp_isFormalAdjoint S k hk hlf)

theorem hodgeBlockOp_isNonnegative (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) : (hodgeBlockOp S k hk hlf).IsNonnegative := by
  rw [hodgeBlockOp_eq_add]
  exact (downBlockOp_isNonnegative S k hk hlf).add (upBlockOp_isNonnegative S k hk hlf)

theorem hodgeTotalOp_isFormalAdjoint (S : WeightedFlagComplex V n)
    (hlf : S.graph.IsLocallyFinite) :
    (hodgeTotalOp S hlf).IsFormalAdjoint (hodgeTotalOp S hlf) := fun u v ↦ by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦
    hodgeBlockOp_isFormalAdjoint S k.1 (Nat.le_of_lt_succ k.2) hlf ⟨u.1 k, u.2 k⟩ ⟨v.1 k, v.2 k⟩

theorem hodgeTotalOp_isNonnegative (S : WeightedFlagComplex V n) (hlf : S.graph.IsLocallyFinite) :
    (hodgeTotalOp S hlf).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; intro u; rw [PiLp.inner_apply, map_sum]
  exact Finset.sum_nonneg fun k _ ↦
    (hodgeBlockOp_isNonnegative S k.1 (Nat.le_of_lt_succ k.2) hlf).re_inner_nonneg ⟨u.1 k, u.2 k⟩

/-- Sesquilinear form `(u, v) ↦ ⟪T u, T v⟫_ℂ` associated with a linear map `T`. -/
def sesqFormOfLM {D H : Type*} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : D →ₗ[ℂ] H) : D →ₗ⋆[ℂ] D →ₗ[ℂ] ℂ where
  toFun u :=
    { toFun := fun v ↦ ⟪T u, T v⟫_ℂ
      map_add' := fun _ _ ↦ by rw [map_add, inner_add_right]
      map_smul' := fun _ _ ↦ by rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_add' _ _ := by ext; simp [map_add, inner_add_left]
  map_smul' _ _ := by ext; simp [map_smul, inner_smul_left]

@[simp] theorem sesqFormOfLM_apply {D H : Type*} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : D →ₗ[ℂ] H) (u v : D) :
    sesqFormOfLM T u v = ⟪T u, T v⟫_ℂ := rfl

private theorem tendsto_zero_of_cauchy_orthog {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {D₁ : Submodule ℂ H₁} {D₂ : Submodule ℂ H₂} (hD₂ : Dense (D₂ : Set H₂))
    (T : D₁ →ₗ[ℂ] H₂) (S : D₂ →ₗ[ℂ] H₁)
    (hadj : ∀ (u : D₁) (g : D₂), ⟪T u, (g : H₂)⟫_ℂ = ⟪(u : H₁), S g⟫_ℂ)
    {f : ℕ → D₁} (hf0 : Tendsto (fun j ↦ (f j : H₁)) atTop (nhds 0))
    (hfc : Tendsto (fun p : ℕ × ℕ ↦ ‖T (f p.1 - f p.2)‖ ^ 2) (atTop ×ˢ atTop) (nhds 0)) :
    Tendsto (fun j ↦ T (f j)) atTop (nhds 0) := by
  have hdist : Tendsto (fun p : ℕ × ℕ ↦ dist (T (f p.1)) (T (f p.2)))
      (atTop : Filter (ℕ × ℕ)) (nhds 0) := by
    rw [← Filter.prod_atTop_atTop_eq]
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hfc
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun p ↦ by
      dsimp only [Function.comp_apply]; rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm, map_sub]
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    ((cauchySeq_iff_tendsto_dist_atTop_0 (u := fun j ↦ T (f j))).mpr hdist)
  have horth : ∀ w ∈ (D₂ : Set H₂), ⟪u, w⟫_ℂ = 0 := fun w hw ↦ by
    let g : D₂ := ⟨w, hw⟩
    have h1 : Tendsto (fun j ↦ ⟪T (f j), w⟫_ℂ) atTop (nhds ⟪u, w⟫_ℂ) :=
      hu.inner tendsto_const_nhds
    have h2 : Tendsto (fun j ↦ ⟪(f j : H₁), S g⟫_ℂ) atTop (nhds ⟪(0 : H₁), S g⟫_ℂ) :=
      hf0.inner tendsto_const_nhds
    rw [inner_zero_left] at h2
    exact tendsto_nhds_unique h1 (h2.congr fun j ↦ (hadj (f j) g).symm)
  let Φ : H₂ → ℂ := fun w ↦ ⟪u, w⟫_ℂ
  have hcl : closure (D₂ : Set H₂) ⊆ Φ ⁻¹' {0} :=
    closure_minimal horth (isClosed_singleton.preimage (continuous_const.inner continuous_id))
  have hu0 : u = 0 := inner_self_eq_zero.mp (Set.mem_singleton_iff.mp (hcl (hD₂ u)))
  simpa [hu0] using hu

private theorem sesqFormOfLM_closable {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {D₁ : Submodule ℂ H₁} {D₂ : Submodule ℂ H₂} (hD₂ : Dense (D₂ : Set H₂))
    (T : D₁ →ₗ[ℂ] H₂) (S : D₂ →ₗ[ℂ] H₁)
    (hadj : ∀ (u : D₁) (g : D₂), ⟪T u, (g : H₂)⟫_ℂ = ⟪(u : H₁), S g⟫_ℂ)
    {f : ℕ → D₁} (hf0 : Tendsto (fun j ↦ (f j : H₁)) atTop (nhds 0))
    (hfq : Tendsto (fun p : ℕ × ℕ ↦ sesqFormOfLM T (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0)) :
    Tendsto (fun j ↦ sesqFormOfLM T (f j) (f j)) atTop (nhds 0) := by
  have hre : Tendsto (fun p : ℕ × ℕ ↦ ‖T (f p.1 - f p.2)‖ ^ 2) (atTop ×ˢ atTop) (nhds 0) :=
    (Complex.continuous_re.continuousAt.tendsto.comp hfq).congr fun p ↦ by
      rw [Function.comp_apply, sesqFormOfLM_apply, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hlim := tendsto_zero_of_cauchy_orthog hD₂ T S hadj hf0 hre
  have hnorm : Tendsto (fun j ↦ ((‖T (f j)‖ ^ 2 : ℝ) : ℂ)) atTop (nhds 0) := by
    have h0 := Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim.norm.pow 2)
    rw [norm_zero, zero_pow (by decide), Complex.ofReal_zero] at h0
    exact h0.congr fun _ ↦ rfl
  exact hnorm.congr fun j ↦ by
    rw [sesqFormOfLM_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow]

/-- Total Hodge sesquilinear form `\mathfrak{q}(u, v) = \langle d u, d v \rangle +
\langle \delta u, \delta v \rangle` on `compactTotalCore S`. -/
def hodgeTotalForm (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees) :
    compactTotalCore S →ₗ⋆[ℂ] compactTotalCore S →ₗ[ℂ] ℂ :=
  sesqFormOfLM (dTotal S hdeg) + sesqFormOfLM ((compactTotalCore S).subtype.comp (δTotal S))

theorem hodgeTotalForm_apply (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (u v : compactTotalCore S) : hodgeTotalForm S hdeg u v =
      ⟪dTotal S hdeg u, dTotal S hdeg v⟫_ℂ +
        ⟪(δTotal S u : TotalWeightedCochain S), (δTotal S v : TotalWeightedCochain S)⟫_ℂ := rfl

theorem hodgeTotalForm_conj_symm (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (u v : compactTotalCore S) : conj (hodgeTotalForm S hdeg u v) = hodgeTotalForm S hdeg v u := by
  simp only [hodgeTotalForm_apply, map_add, inner_conj_symm]

theorem hodgeTotalForm_self (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (u : compactTotalCore S) : hodgeTotalForm S hdeg u u =
      ((‖dTotal S hdeg u‖ ^ 2 + ‖(δTotal S u : TotalWeightedCochain S)‖ ^ 2 : ℝ) : ℂ) := by
  rw [hodgeTotalForm_apply, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_add]

theorem hodgeTotalForm_nonneg (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    (u : compactTotalCore S) : 0 ≤ (hodgeTotalForm S hdeg u u).re := by
  rw [hodgeTotalForm_self, Complex.ofReal_re]; positivity

/-- **Proposition (`prop:2-5-1`)**: `hodgeTotalForm` is closable on `TotalWeightedCochain S`. -/
theorem hodgeTotalForm_closable (S : WeightedFlagComplex V n) (hdeg : S.HasFiniteUpDegrees)
    {f : ℕ → compactTotalCore S}
    (hf0 : Tendsto (fun j ↦ (f j : TotalWeightedCochain S)) atTop (nhds 0))
    (hfq : Tendsto (fun p : ℕ × ℕ ↦ hodgeTotalForm S hdeg (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0)) :
    Tendsto (fun j ↦ hodgeTotalForm S hdeg (f j) (f j)) atTop (nhds 0) := by
  have hre : Tendsto (fun p : ℕ × ℕ ↦ (hodgeTotalForm S hdeg (f p.1 - f p.2) (f p.1 - f p.2)).re)
      (atTop ×ˢ atTop) (nhds 0) :=
    (Complex.continuous_re.continuousAt.tendsto.comp hfq).congr fun _ ↦ rfl
  have hd_c : Tendsto (fun p : ℕ × ℕ ↦ ‖dTotal S hdeg (f p.1 - f p.2)‖ ^ 2)
      (atTop ×ˢ atTop) (nhds 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun p ↦ by
      rw [hodgeTotalForm_self, Complex.ofReal_re]; exact le_add_of_nonneg_right (sq_nonneg _)) hre
  have hδ_c : Tendsto (fun p : ℕ × ℕ ↦ ‖(δTotal S (f p.1 - f p.2) : TotalWeightedCochain S)‖ ^ 2)
      (atTop ×ˢ atTop) (nhds 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun p ↦ by
      rw [hodgeTotalForm_self, Complex.ofReal_re]; exact le_add_of_nonneg_left (sq_nonneg _)) hre
  have hd0 := tendsto_zero_of_cauchy_orthog (dense_compactTotalCore S) (dTotal S hdeg)
    ((compactTotalCore S).subtype.comp (δTotal S)) (inner_dTotal_eq_codiffTotal hdeg) hf0 hd_c
  have hδ0 := tendsto_zero_of_cauchy_orthog (dense_compactTotalCore S)
    ((compactTotalCore S).subtype.comp (δTotal S)) (dTotal S hdeg)
    (fun u g ↦ by
      simp only [LinearMap.comp_apply, Submodule.coe_subtype]
      rw [← inner_conj_symm _ (g : TotalWeightedCochain S),
        ← inner_dTotal_eq_codiffTotal hdeg g u, inner_conj_symm])
    hf0 hδ_c
  have hsum : Tendsto (fun j ↦ ‖dTotal S hdeg (f j)‖ ^ 2 +
      ‖(δTotal S (f j) : TotalWeightedCochain S)‖ ^ 2) atTop (nhds 0) := by
    simpa using (hd0.norm.pow 2).add (hδ0.norm.pow 2)
  have hc : Tendsto (fun j ↦ ((‖dTotal S hdeg (f j)‖ ^ 2 +
      ‖(δTotal S (f j) : TotalWeightedCochain S)‖ ^ 2 : ℝ) : ℂ)) atTop (nhds 0) := by
    have h0 := Complex.continuous_ofReal.continuousAt.tendsto.comp hsum
    rw [Complex.ofReal_zero] at h0; exact h0.congr fun _ ↦ rfl
  exact hc.congr fun j ↦ (hodgeTotalForm_self S hdeg (f j)).symm

/-- Down-Laplacian sesquilinear form `\mathfrak{q}_k^-(u, v) = \langle \delta^k u, \delta^k v
\rangle_{k-1}` on `compactSkewCore S k hk`. -/
def downBlockForm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) :
    compactSkewCore S k hk →ₗ⋆[ℂ] compactSkewCore S k hk →ₗ[ℂ] ℂ :=
  match k with
  | 0 => 0
  | k' + 1 => sesqFormOfLM (codiffCoreLM S k' (Nat.le_of_succ_le hk) (hk1 := hk))

/-- Up-Laplacian sesquilinear form `\mathfrak{q}_k^+(u, v) = \langle d^{k+1} u, d^{k+1} v
\rangle_{k+1}` on `compactSkewCore S k hk`. -/
def upBlockForm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    compactSkewCore S k hk →ₗ⋆[ℂ] compactSkewCore S k hk →ₗ[ℂ] ℂ :=
  if hlt : k < n then sesqFormOfLM (coboundaryCoreLM S k hlt hdeg) else 0

/-- Degree-`k` Hodge sesquilinear form `\mathfrak{q}_k = \mathfrak{q}_k^+ + \mathfrak{q}_k^-`
(`cor:3-1`) on `compactSkewCore S k hk`. -/
def hodgeBlockForm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    compactSkewCore S k hk →ₗ⋆[ℂ] compactSkewCore S k hk →ₗ[ℂ] ℂ :=
  upBlockForm S k hk hdeg + downBlockForm S k hk

theorem downBlockForm_conj_symm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (u v : compactSkewCore S k hk) :
    conj (downBlockForm S k hk u v) = downBlockForm S k hk v u := by
  cases k with
  | zero => simp [downBlockForm]
  | succ k' => rw [downBlockForm, sesqFormOfLM_apply, sesqFormOfLM_apply, inner_conj_symm]

theorem downBlockForm_nonneg (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (u : compactSkewCore S k hk) :
    0 ≤ (downBlockForm S k hk u u).re ∧ (downBlockForm S k hk u u).im = 0 := by
  cases k with
  | zero => simp [downBlockForm]
  | succ k' =>
    rw [downBlockForm, sesqFormOfLM_apply, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩

theorem upBlockForm_conj_symm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u v : compactSkewCore S k hk) :
    conj (upBlockForm S k hk hdeg u v) = upBlockForm S k hk hdeg v u := by
  by_cases hlt : k < n
  · simp only [upBlockForm, hlt, ↓reduceDIte, sesqFormOfLM_apply, inner_conj_symm]
  · simp [upBlockForm, hlt]

theorem upBlockForm_nonneg (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u : compactSkewCore S k hk) :
    0 ≤ (upBlockForm S k hk hdeg u u).re ∧ (upBlockForm S k hk hdeg u u).im = 0 := by
  by_cases hlt : k < n
  · simp only [upBlockForm, hlt, ↓reduceDIte, sesqFormOfLM_apply,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, trivial⟩
  · simp [upBlockForm, hlt]

theorem hodgeBlockForm_conj_symm (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u v : compactSkewCore S k hk) :
    conj (hodgeBlockForm S k hk hdeg u v) = hodgeBlockForm S k hk hdeg v u := by
  simp only [hodgeBlockForm, LinearMap.add_apply, map_add, upBlockForm_conj_symm,
    downBlockForm_conj_symm]

theorem hodgeBlockForm_nonneg (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u : compactSkewCore S k hk) :
    0 ≤ (hodgeBlockForm S k hk hdeg u u).re ∧ (hodgeBlockForm S k hk hdeg u u).im = 0 := by
  have hu := upBlockForm_nonneg S k hk hdeg u; have hd := downBlockForm_nonneg S k hk u
  simp only [hodgeBlockForm, LinearMap.add_apply, Complex.add_re, Complex.add_im]
  exact ⟨add_nonneg hu.1 hd.1, by simp [hu.2, hd.2]⟩

theorem hodgeTotalForm_eq_sum_hodgeBlockForm (S : WeightedFlagComplex V n)
    (hdeg : S.HasFiniteUpDegrees) (u v : compactTotalCore S) :
    hodgeTotalForm S hdeg u v = ∑ k : Fin (n + 1),
      hodgeBlockForm S k.1 (Nat.le_of_lt_succ k.2) hdeg ⟨u.1 k, u.2 k⟩ ⟨v.1 k, v.2 k⟩ := by
  rw [hodgeTotalForm_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc]
  have hz₁ : (dTotal S hdeg u) 0 = 0 := rfl
  have hz₂ : (δTotal S u : TotalWeightedCochain S) (Fin.last n) = 0 := δTotal_apply_last S u
  rw [hz₁, hz₂, inner_zero_left, inner_zero_left, zero_add, add_zero]
  simp_rw [hodgeBlockForm, LinearMap.add_apply, Finset.sum_add_distrib]
  have hupn : upBlockForm S (Fin.last n).1 (Nat.le_of_lt_succ (Fin.last n).2) hdeg
      ⟨u.1 (Fin.last n), u.2 (Fin.last n)⟩ ⟨v.1 (Fin.last n), v.2 (Fin.last n)⟩ = 0 := by
    simp [upBlockForm]
  have hdn0 : downBlockForm S (0 : Fin (n + 1)).1 (Nat.le_of_lt_succ (0 : Fin (n + 1)).2)
      ⟨u.1 0, u.2 0⟩ ⟨v.1 0, v.2 0⟩ = 0 := by
    change downBlockForm S 0 (Nat.zero_le n) ⟨u.1 0, u.2 0⟩ ⟨v.1 0, v.2 0⟩ = 0
    simp [downBlockForm]
  congr 1
  · rw [Fin.sum_univ_castSucc, hupn, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [upBlockForm, j.2, coboundaryCoreLM,
      dTotal_apply_succ]
  · rw [Fin.sum_univ_succ, hdn0, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [downBlockForm, codiffCoreLM,
      δTotal_apply_castSucc]

theorem downBlockForm_closable (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) {f : ℕ → compactSkewCore S k hk}
    (hf0 : Tendsto (fun j ↦ (f j : WeightedL2Cochain S k hk)) atTop (nhds 0))
    (hfq : Tendsto (fun p : ℕ × ℕ ↦ downBlockForm S k hk (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0)) :
    Tendsto (fun j ↦ downBlockForm S k hk (f j) (f j)) atTop (nhds 0) := by
  cases k with
  | zero => simp [downBlockForm]
  | succ k' =>
    exact sesqFormOfLM_closable (dense_compactSkewCore S k' (Nat.le_of_succ_le hk))
      (codiffCoreLM S k' (Nat.le_of_succ_le hk) (hk1 := hk)) (coboundaryCoreLM S k' hk hdeg)
      (fun u g ↦ by
        change ⟪codifferentialWeighted S k' (Nat.le_of_succ_le hk) u.1 u.2, g.1⟫_ℂ =
          ⟪u.1, coboundaryWeighted S k' hk hdeg g.1 g.2⟫_ℂ
        rw [← inner_conj_symm _ g.1, ← inner_coboundaryWeighted_eq_codiffWeighted hk hdeg g.2 u.2,
          inner_conj_symm])
      hf0 hfq

theorem upBlockForm_closable (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) {f : ℕ → compactSkewCore S k hk}
    (hf0 : Tendsto (fun j ↦ (f j : WeightedL2Cochain S k hk)) atTop (nhds 0))
    (hfq : Tendsto (fun p : ℕ × ℕ ↦ upBlockForm S k hk hdeg (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0)) :
    Tendsto (fun j ↦ upBlockForm S k hk hdeg (f j) (f j)) atTop (nhds 0) := by
  by_cases hlt : k < n
  · simp only [upBlockForm, hlt, ↓reduceDIte] at hfq ⊢
    exact sesqFormOfLM_closable (dense_compactSkewCore S (k + 1) (Nat.succ_le_of_lt hlt))
      (coboundaryCoreLM S k hlt hdeg) (codiffCoreLM S k hk (hk1 := Nat.succ_le_of_lt hlt))
      (fun u g ↦ inner_coboundaryWeighted_eq_codiffWeighted hlt hdeg u.2 g.2) hf0 hfq
  · simp [upBlockForm, hlt]

/-- **Corollary (`cor:3-1`)**: each degree-`k` Hodge form `hodgeBlockForm` is closable on
`WeightedL2Cochain S k hk`. -/
theorem hodgeBlockForm_closable (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) {f : ℕ → compactSkewCore S k hk}
    (hf0 : Tendsto (fun j ↦ (f j : WeightedL2Cochain S k hk)) atTop (nhds 0))
    (hfq : Tendsto (fun p : ℕ × ℕ ↦ hodgeBlockForm S k hk hdeg (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0)) :
    Tendsto (fun j ↦ hodgeBlockForm S k hk hdeg (f j) (f j)) atTop (nhds 0) := by
  have hre : Tendsto (fun p : ℕ × ℕ ↦
      (hodgeBlockForm S k hk hdeg (f p.1 - f p.2) (f p.1 - f p.2)).re)
      (atTop ×ˢ atTop) (nhds 0) := by
    have h0 := (Complex.continuous_re.continuousAt.tendsto.comp hfq).congr fun _ ↦ rfl
    rwa [Complex.zero_re] at h0
  have hup_re : Tendsto (fun p : ℕ × ℕ ↦
      (upBlockForm S k hk hdeg (f p.1 - f p.2) (f p.1 - f p.2)).re) (atTop ×ˢ atTop) (nhds 0) :=
    squeeze_zero (fun p ↦ (upBlockForm_nonneg S k hk hdeg _).1) (fun p ↦ by
      rw [hodgeBlockForm, LinearMap.add_apply, LinearMap.add_apply, Complex.add_re]
      exact le_add_of_nonneg_right (downBlockForm_nonneg S k hk _).1) hre
  have hdn_re : Tendsto (fun p : ℕ × ℕ ↦
      (downBlockForm S k hk (f p.1 - f p.2) (f p.1 - f p.2)).re) (atTop ×ˢ atTop) (nhds 0) :=
    squeeze_zero (fun p ↦ (downBlockForm_nonneg S k hk _).1) (fun p ↦ by
      rw [hodgeBlockForm, LinearMap.add_apply, LinearMap.add_apply, Complex.add_re]
      exact le_add_of_nonneg_left (upBlockForm_nonneg S k hk hdeg _).1) hre
  have hup := upBlockForm_closable S k hk hdeg hf0
    (by
      have hup_c := Complex.continuous_ofReal.continuousAt.tendsto.comp hup_re
      rw [Complex.ofReal_zero] at hup_c
      exact hup_c.congr fun p ↦ Complex.ext (Complex.ofReal_re _)
        (by rw [Complex.ofReal_im, (upBlockForm_nonneg S k hk hdeg _).2]))
  have hdn := downBlockForm_closable S k hk hdeg hf0
    (by
      have hdn_c := Complex.continuous_ofReal.continuousAt.tendsto.comp hdn_re
      rw [Complex.ofReal_zero] at hdn_c
      exact hdn_c.congr fun p ↦ Complex.ext (Complex.ofReal_re _)
        (by rw [Complex.ofReal_im, (downBlockForm_nonneg S k hk _).2]))
  simpa only [hodgeBlockForm, LinearMap.add_apply, add_zero] using hup.add hdn

end GreensIdentityAndForms

/-! ### 6. Non-vacuous intended-domain witness on `triangleFlagComplex` -/

noncomputable section FormsIntendedWitness

/-- Non-vacuous intended-domain witness on `triangleFlagComplex`. -/
theorem triangleFlagComplex_forms_witness :
    ∃ (u v : compactTotalCore triangleFlagComplex),
      gaussBonnetTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u ≠ 0 ∧
      hodgeTotalOp triangleFlagComplex isLocallyFinite_triangleFlagComplex ⟨u.1, u.2⟩ ≠ 0 ∧
      hodgeTotalOp triangleFlagComplex isLocallyFinite_triangleFlagComplex =
        (gaussBonnetTotalOp triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex).comp
          (gaussBonnetTotalOp triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex)
          (gaussBonnetTotal_mem_compactTotalCore isLocallyFinite_triangleFlagComplex) ∧
      ⟪dTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u,
        (v : TotalWeightedCochain triangleFlagComplex)⟫_ℂ =
        ⟪(u : TotalWeightedCochain triangleFlagComplex),
          (δTotal triangleFlagComplex v : TotalWeightedCochain triangleFlagComplex)⟫_ℂ ∧
      ⟪dTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u,
        (v : TotalWeightedCochain triangleFlagComplex)⟫_ℂ ≠ 0 ∧
      0 < (hodgeTotalForm triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u u).re := by
  let G := triangleFlagComplex.graph.toSimpleGraph
  have hadj : ∀ {a b : Fin 3}, a ≠ b → G.Adj a b := fun {a b} hab ↦ by
    change (WeightedGraph.unit (⊤ : SimpleGraph (Fin 3))).toSimpleGraph.Adj a b
    rwa [WeightedGraph.unit_toSimpleGraph, SimpleGraph.top_adj]
  have hfin0 : Finite (OrderedClique G 0) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let f₀ : OrderedClique G 0 → ℂ := fun x ↦ if x.1 0 = 0 then 1 else 0
  have hf₀ : IsSkewCochain G 0 f₀ := fun x π ↦ by
    have hπ : π = 1 := Equiv.ext fun i ↦ by rw [Fin.eq_zero (π i), Fin.eq_zero i]; rfl
    subst hπ; simp [f₀]
  let w₀ := weightedL2OfCompact triangleFlagComplex (by omega : 0 ≤ 2) f₀ hf₀ (Set.toFinite _)
  let u : compactTotalCore triangleFlagComplex :=
    ⟨WithLp.toLp 2 (Fin.cases (motive := fun k : Fin 3 ↦
        WeightedL2Cochain triangleFlagComplex k.1 (Nat.le_of_lt_succ k.2)) w₀ (fun _ ↦ 0)),
      fun k ↦ Fin.cases (motive := fun k : Fin 3 ↦ _ ∈ compactSkewCore _ k.1 _)
        (weightedL2OfCompact_mem_compactSkewCore triangleFlagComplex (by omega : 0 ≤ 2) f₀ hf₀
          (Set.toFinite _))
        (fun _ ↦ (compactSkewCore _ _ _).zero_mem) k⟩
  let e₀₁ : OrderedClique G 1 :=
    ⟨![0, 1], fun i j hij ↦ hadj (by fin_cases i <;> fin_cases j <;> simp_all)⟩
  let w₁ := weightedL2OfCompact triangleFlagComplex (by omega : 1 ≤ 2) (skewIndicator G 1 e₀₁)
    (isSkewCochain_skewIndicator e₀₁) (finite_support_skewIndicator e₀₁)
  let v : compactTotalCore triangleFlagComplex :=
    ⟨WithLp.toLp 2 (Fin.cases (motive := fun k : Fin 3 ↦
        WeightedL2Cochain triangleFlagComplex k.1 (Nat.le_of_lt_succ k.2)) 0
        (Fin.cases (motive := fun j : Fin 2 ↦ WeightedL2Cochain triangleFlagComplex j.succ.1 _)
          w₁ (fun _ ↦ 0))),
      fun k ↦ Fin.cases (motive := fun k : Fin 3 ↦ _ ∈ compactSkewCore _ k.1 _)
        (compactSkewCore _ _ _).zero_mem
        (Fin.cases (motive := fun j : Fin 2 ↦ _ ∈ compactSkewCore _ j.succ.1 _)
          (weightedL2OfCompact_mem_compactSkewCore triangleFlagComplex (by omega : 1 ≤ 2)
            (skewIndicator G 1 e₀₁) (isSkewCochain_skewIndicator e₀₁)
            (finite_support_skewIndicator e₀₁))
          (fun _ ↦ (compactSkewCore _ _ _).zero_mem)) k⟩
  have he0 : e₀₁.1 0 = 0 := rfl
  have he1 : e₀₁.1 1 = 1 := rfl
  have heval : coboundary G 0 f₀ e₀₁ = -1 := by
    rw [coboundary_def, Fin.sum_univ_two]
    simp [f₀, he0, he1]
  have hd_nz : dTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u ≠ 0 := by
    intro hd
    have h1 := congr_arg
      (fun z : TotalWeightedCochain triangleFlagComplex ↦ (z 1).toCochain e₀₁) hd
    simp only [PiLp.zero_apply, WeightedL2Cochain.toCochain_zero] at h1
    have h1_def : (dTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u) 1 =
        coboundaryWeighted triangleFlagComplex 0 (by omega)
          hasFiniteUpDegrees_triangleFlagComplex w₀ (u.2 0) := rfl
    have hco : (coboundaryWeighted triangleFlagComplex 0 (by omega)
        hasFiniteUpDegrees_triangleFlagComplex w₀ (u.2 0)).toCochain =
        coboundary G 0 w₀.toCochain :=
      toCochain_coboundaryWeighted triangleFlagComplex 0 (by omega)
        hasFiniteUpDegrees_triangleFlagComplex w₀ (u.2 0)
    have hwo : w₀.toCochain = f₀ :=
      toCochain_weightedL2OfCompact triangleFlagComplex (by omega : 0 ≤ 2) f₀ hf₀ (Set.toFinite _)
    rw [h1_def, hco, hwo, heval] at h1; norm_num at h1
  have hδu : (δTotal triangleFlagComplex u : TotalWeightedCochain triangleFlagComplex) = 0 := by
    refine PiLp.ext fun k ↦ ?_; fin_cases k
    · change (δTotal triangleFlagComplex u : TotalWeightedCochain triangleFlagComplex)
        (0 : Fin 2).castSucc = 0
      rw [δTotal_apply_castSucc]
      change codifferentialWeighted triangleFlagComplex 0 (by omega)
        (0 : WeightedL2Cochain triangleFlagComplex 1 (by omega)) _ = 0
      rw [codifferentialWeighted_zero]
    · change (δTotal triangleFlagComplex u : TotalWeightedCochain triangleFlagComplex)
        (1 : Fin 2).castSucc = 0
      rw [δTotal_apply_castSucc]
      change codifferentialWeighted triangleFlagComplex 1 (by omega)
        (0 : WeightedL2Cochain triangleFlagComplex 2 (by omega)) _ = 0
      rw [codifferentialWeighted_zero]
    · exact δTotal_apply_last triangleFlagComplex u
  have hpos : 0 < (hodgeTotalForm triangleFlagComplex
      hasFiniteUpDegrees_triangleFlagComplex u u).re := by
    rw [hodgeTotalForm_self, Complex.ofReal_re, hδu, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd_nz)
  have hinner_nz : ⟪dTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u,
      (v : TotalWeightedCochain triangleFlagComplex)⟫_ℂ ≠ 0 := by
    have hpair : ⟪(v : TotalWeightedCochain triangleFlagComplex),
        dTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u⟫_ℂ = -1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      have hv0 : (v : TotalWeightedCochain triangleFlagComplex) 0 = 0 := rfl
      have hv1 : (v : TotalWeightedCochain triangleFlagComplex) 1 = w₁ := rfl
      have hv2 : (v : TotalWeightedCochain triangleFlagComplex) 2 = 0 := rfl
      have hd1 : (dTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u) 1 =
          coboundaryWeighted triangleFlagComplex 0 (by omega)
            hasFiniteUpDegrees_triangleFlagComplex w₀
            (weightedL2OfCompact_mem_compactSkewCore triangleFlagComplex (by omega : 0 ≤ 2) f₀ hf₀
              (Set.toFinite _)) := rfl
      have hw1 : triangleFlagComplex.weightOnClique e₀₁ = 1 :=
        WeightedFlagComplex.unit_weightOnClique (by norm_num) (by norm_num) e₀₁
      rw [hv0, hv1, hv2, hd1, inner_zero_left, inner_zero_left, zero_add, add_zero,
        weightedL2_inner_eq_tsum, toCochain_weightedL2OfCompact, toCochain_coboundaryWeighted,
        toCochain_weightedL2OfCompact,
        tsum_skewIndicator_mul e₀₁ (isSkewCochain_coboundary hf₀), hw1, heval]
      norm_num
    intro h0
    have hstar : ⟪(v : TotalWeightedCochain triangleFlagComplex),
        dTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u⟫_ℂ = 0 := by
      rw [← inner_conj_symm, h0, map_zero]
    rw [hpair] at hstar; norm_num at hstar
  have hL_nz : hodgeTotalOp triangleFlagComplex isLocallyFinite_triangleFlagComplex
      ⟨u.1, u.2⟩ ≠ 0 := by
    intro hL
    have happly : ∀ (A B : TotalWeightedCochain triangleFlagComplex →ₗ.[ℂ]
        TotalWeightedCochain triangleFlagComplex) (h : A = B) (x : A.domain),
        (A x : TotalWeightedCochain triangleFlagComplex) = B ⟨x.1, h ▸ x.2⟩ := by
      rintro A _ rfl x; rfl
    have hL_eq := happly _ _
      (hodgeTotalOp_eq_gaussBonnet_sq triangleFlagComplex isLocallyFinite_triangleFlagComplex)
      ⟨u.1, u.2⟩
    have hdiag : ⟪(u : TotalWeightedCochain triangleFlagComplex),
        hodgeTotalOp triangleFlagComplex isLocallyFinite_triangleFlagComplex ⟨u.1, u.2⟩⟫_ℂ =
        hodgeTotalForm triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u u := by
      rw [hL_eq]
      change ⟪(u : TotalWeightedCochain triangleFlagComplex),
        gaussBonnetTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex
          ⟨gaussBonnetTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u,
            gaussBonnetTotal_mem_compactTotalCore isLocallyFinite_triangleFlagComplex u⟩⟫_ℂ = _
      have hsym := (gaussBonnetTotalOp_isFormalAdjoint triangleFlagComplex
        hasFiniteUpDegrees_triangleFlagComplex u
        ⟨gaussBonnetTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u,
          gaussBonnetTotal_mem_compactTotalCore isLocallyFinite_triangleFlagComplex u⟩).symm
      change ⟪(u : TotalWeightedCochain triangleFlagComplex),
        gaussBonnetTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex
          ⟨gaussBonnetTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u, _⟩⟫_ℂ =
        ⟪gaussBonnetTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u,
          gaussBonnetTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u⟫_ℂ at hsym
      rw [hsym, gaussBonnetTotal_apply, inner_add_left, inner_add_right,
        inner_add_right, inner_dTotal_δTotal_eq_zero,
        show ⟪(δTotal triangleFlagComplex u : TotalWeightedCochain triangleFlagComplex),
          dTotal triangleFlagComplex hasFiniteUpDegrees_triangleFlagComplex u⟫_ℂ = 0 by
          rw [← inner_conj_symm, inner_dTotal_δTotal_eq_zero, map_zero],
        add_zero, zero_add, hodgeTotalForm_apply]
    rw [hL, inner_zero_right] at hdiag
    have hre0 := congr_arg Complex.re hdiag; rw [Complex.zero_re] at hre0; linarith
  refine ⟨u, v, ?_, hL_nz,
    hodgeTotalOp_eq_gaussBonnet_sq triangleFlagComplex isLocallyFinite_triangleFlagComplex,
    inner_dTotal_eq_codiffTotal hasFiniteUpDegrees_triangleFlagComplex u v, hinner_nz, hpos⟩
  rw [gaussBonnetTotal_apply, hδu, add_zero]; exact hd_nz

end FormsIntendedWitness

section BlockAPI

variable {V : Type*} {n : ℕ}

@[simp] theorem coboundaryCoreLM_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k < n)
    (hdeg : S.HasFiniteUpDegrees) (f : compactSkewCore S k (Nat.le_of_lt hk)) :
    coboundaryCoreLM S k hk hdeg f = coboundaryWeighted S k hk hdeg f.1 f.2 := rfl

@[simp] theorem codiffCoreLM_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    {hk1 : k + 1 ≤ n} (f : compactSkewCore S (k + 1) hk1) :
    codiffCoreLM S k hk (hk1 := hk1) f = codifferentialWeighted S k hk f.1 f.2 := rfl

@[simp] theorem downBlockCoreLM_zero (S : WeightedFlagComplex V n) (hk : 0 ≤ n)
    (hlf : S.graph.IsLocallyFinite) : downBlockCoreLM S 0 hk hlf = 0 := rfl

theorem downBlockCoreLM_succ_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k + 1 ≤ n)
    (hlf : S.graph.IsLocallyFinite) (f : compactSkewCore S (k + 1) hk) :
    downBlockCoreLM S (k + 1) hk hlf f =
      coboundaryWeighted S k hk hlf.hasFiniteUpDegrees
        (codifferentialWeighted S k (Nat.le_of_succ_le hk) f.1 f.2)
        (codifferentialWeighted_mem_compactSkewCore S k (Nat.le_of_succ_le hk) f.1 f.2) := rfl

theorem upBlockCoreLM_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) (f : compactSkewCore S k hk) :
    upBlockCoreLM S k hk hlf f =
      if hlt : k < n then
        codifferentialWeighted S k hk (hk1 := Nat.succ_le_of_lt hlt)
          (coboundaryWeighted S k hlt hlf.hasFiniteUpDegrees f.1 f.2)
          (coboundaryWeighted_mem_compactSkewCore hlf hlt f.2)
      else 0 := by
  by_cases hlt : k < n
  · simp only [upBlockCoreLM, hlt, ↓reduceDIte]; rfl
  · simp [upBlockCoreLM, hlt]

theorem downBlockOp_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) (f : (downBlockOp S k hk hlf).domain) :
    downBlockOp S k hk hlf f = downBlockCoreLM S k hk hlf ⟨f.1, f.2⟩ := rfl

theorem upBlockOp_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) (f : (upBlockOp S k hk hlf).domain) :
    upBlockOp S k hk hlf f = upBlockCoreLM S k hk hlf ⟨f.1, f.2⟩ := rfl

theorem hodgeBlockOp_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hlf : S.graph.IsLocallyFinite) (f : (hodgeBlockOp S k hk hlf).domain) :
    hodgeBlockOp S k hk hlf f =
      downBlockOp S k hk hlf ⟨f.1, f.2⟩ + upBlockOp S k hk hlf ⟨f.1, f.2⟩ := rfl

@[simp] theorem downBlockForm_zero (S : WeightedFlagComplex V n) (hk : 0 ≤ n) :
    downBlockForm S 0 hk = 0 := rfl

theorem downBlockForm_succ_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k + 1 ≤ n)
    (u v : compactSkewCore S (k + 1) hk) :
    downBlockForm S (k + 1) hk u v =
      ⟪codifferentialWeighted S k (Nat.le_of_succ_le hk) u.1 u.2,
        codifferentialWeighted S k (Nat.le_of_succ_le hk) v.1 v.2⟫_ℂ := rfl

theorem upBlockForm_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u v : compactSkewCore S k hk) :
    upBlockForm S k hk hdeg u v =
      if hlt : k < n then
        ⟪coboundaryWeighted S k hlt hdeg u.1 u.2, coboundaryWeighted S k hlt hdeg v.1 v.2⟫_ℂ
      else 0 := by
  by_cases hlt : k < n <;> simp [upBlockForm, hlt, sesqFormOfLM]

theorem hodgeBlockForm_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) :
    hodgeBlockForm S k hk hdeg = upBlockForm S k hk hdeg + downBlockForm S k hk := rfl

@[simp] theorem hodgeBlockForm_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (u v : compactSkewCore S k hk) :
    hodgeBlockForm S k hk hdeg u v =
      upBlockForm S k hk hdeg u v + downBlockForm S k hk u v := rfl

end BlockAPI

end Papers.arxiv_2510_15546
