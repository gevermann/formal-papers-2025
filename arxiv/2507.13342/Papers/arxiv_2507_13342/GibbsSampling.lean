module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Placke, Grace M. Sommers, Nikolas
   P. Breuckmann, Tibor Rakovszky, Vedika Khemani, "Expansion creates spin-glass order in
   finite-connectivity models: a rigorous and intuitive approach from the theory of LDPC codes",
   arXiv:2507.13342 (v1), https://arxiv.org/abs/2507.13342. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerCode
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2507_13342.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Gibbs Sampling and Symmetrized Tanner Equilibrium

Formalization of Appendix G (`app:gibbs_samples`: sampling from the global Gibbs distribution with
no redundancies, local symmetrized redundancies, and constant redundancies) and Appendix H.5
(`sec:complexity-tree`: exact symmetrized Tanner partition function, free-energy density, and
mean energy density) of Placke et al., "Expansion creates spin-glass order in finite-connectivity
models: a rigorous and intuitive approach from the theory of LDPC codes" (`arXiv:2507.13342v1`),
proved under standard Lean axioms.

## Main declarations

- **Gibbs sampling without redundancies**: `bernoulliSyndromeProb`,
  `sum_bernoulliSyndromeProb_eq_one`, `IsFullRank.gibbsProb_eq_prod_bernoulli`,
  `IsFullRank.gibbsProb_eq_bernoulliSyndromeProb_div_card_checkedBy`,
  `IsFullRank.sum_bernoulliSyndromeProb_pushforward_eq_gibbsProb`.
- **Symmetrized local codes and Tanner equilibrium**: `symmetrizedMatrix`,
  `symmetrizedMatrix_mulVec_apply`, `hammingNorm_symmetrizedMatrix_mulVec`,
  `symmetrizedTannerEnergy`, `symmetrizedTannerEnergy_eq_sum_checkedBy`,
  `symmetrizedTannerEnergy_eq_sum_hammingNorm`, `symmetrizedTannerPartition`,
  `symmetrizedTannerMeanEnergy`, `symmetrizedTanner_partition_eq`,
  `symmetrizedTanner_meanEnergy_eq`, `symmetrizedTanner_meanEnergy_eq_of_isRegularOfDegree`,
  `symmetrizedTanner_energyDensity_eq`, `symmetrizedTanner_logPartitionDensity_eq`,
  `symmetrizedLocalSyndromeProb`, `sum_symmetrizedLocalSyndromeProb_eq_one`,
  `symmetrizedTanner_sum_localSyndromeProb_pushforward_eq_gibbsProb`.
- **Constant redundancies and even-weight parity syndromes**: `card_fiber_mulVec_of_mem_range`,
  `card_range_mulVecLin_eq`, `card_range_mulVecLin_div`,
  `vecMul_one_eq_zero_iff_even_hammingNorm_col`,
  `mem_range_iff_even_hammingNorm_of_even_cols`, `postselectedSyndromeProb`,
  `sum_postselectedSyndromeProb_eq_one`,
  `sum_postselectedSyndromeProb_pushforward_eq_gibbsProb`.

## Source correspondence

Corresponds to `main_classical_ldpc_arXiv.tex`
(`arXiv:2507.13342v1`):
- Appendix G.1 (`\label{eq:app:syndrom_iid}`): `bernoulliSyndromeProb`,
  `IsFullRank.gibbsProb_eq_prod_bernoulli`,
  `IsFullRank.gibbsProb_eq_bernoulliSyndromeProb_div_card_checkedBy`,
  `IsFullRank.sum_bernoulliSyndromeProb_pushforward_eq_gibbsProb`.
- Appendix G.2 and Appendix H.5 (`\label{eq:symm-check}`, `\label{eq:app:p_syndrome_dependent}`,
  `\label{eq:E-G}`, `\label{eq:f-para}`): `symmetrizedMatrix`,
  `hammingNorm_symmetrizedMatrix_mulVec`, `symmetrizedTannerEnergy`,
  `symmetrizedTannerPartition`, `symmetrizedTannerMeanEnergy`, `symmetrizedTanner_partition_eq`,
  `symmetrizedTanner_meanEnergy_eq`, `symmetrizedTanner_energyDensity_eq`,
  `symmetrizedTanner_logPartitionDensity_eq`, `symmetrizedLocalSyndromeProb`,
  `sum_symmetrizedLocalSyndromeProb_eq_one`,
  `symmetrizedTanner_sum_localSyndromeProb_pushforward_eq_gibbsProb`.
- Appendix G.3: `card_fiber_mulVec_of_mem_range`, `card_range_mulVecLin_eq`,
  `card_range_mulVecLin_div`, `vecMul_one_eq_zero_iff_even_hammingNorm_col`,
  `mem_range_iff_even_hammingNorm_of_even_cols`, `postselectedSyndromeProb`,
  `sum_postselectedSyndromeProb_eq_one`,
  `sum_postselectedSyndromeProb_pushforward_eq_gibbsProb`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_13342

open Finset Function
open scoped Matrix

/-! ### 1. Linear-Algebra Fiber Helpers and Appendix G.1: Gibbs Sampling Without Redundancies -/

section GibbsSamplingNoRedundancies

private lemma sum_zmod2_real (f : ZMod 2 → ℝ) : ∑ z : ZMod 2, f z = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

private lemma card_fiber_mulVec_general {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix ι κ (ZMod 2)) {s : ι → ZMod 2} (hs : s ∈ LinearMap.range H.mulVecLin) :
    #(Finset.univ.filter fun x : κ → ZMod 2 ↦ H *ᵥ x = s) = 2 ^ (Fintype.card κ - H.rank) := by
  obtain ⟨x₀, hx₀⟩ := hs; change H *ᵥ x₀ = s at hx₀
  have hbij : #(Finset.univ.filter fun x : κ → ZMod 2 ↦ H *ᵥ x = s) =
      #(Finset.univ.filter fun x : κ → ZMod 2 ↦ H *ᵥ x = 0) :=
    (Finset.card_bij (fun x _ ↦ x + x₀)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Matrix.mulVec_add, (Finset.mem_filter.mp hx).2, hx₀, zero_add]⟩)
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun y hy ↦ ⟨y - x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Matrix.mulVec_sub, (Finset.mem_filter.mp hy).2, hx₀, sub_self]⟩,
        sub_add_cancel y x₀⟩)).symm
  rw [hbij]; classical
  rw [show #(Finset.univ.filter fun x : κ → ZMod 2 ↦ H *ᵥ x = 0) = Fintype.card H.checkedBy by
      rw [Fintype.card_subtype]
      exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Matrix.mem_checkedBy_iff.symm),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := H.checkedBy), ZMod.card,
    Matrix.finrank_checkedBy]

private lemma sum_comp_mulVec_surj {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {H : Matrix ι κ (ZMod 2)}
    (hsurj : Function.Surjective H.mulVecLin) (g : (ι → ZMod 2) → ℝ) :
    ∑ x : κ → ZMod 2, g (H *ᵥ x) =
      (2 : ℝ) ^ (Fintype.card κ - H.rank) * ∑ s : ι → ZMod 2, g s := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (g := fun x ↦ H *ᵥ x),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ hx ↦ by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const,
    nsmul_eq_mul, card_fiber_mulVec_general H (hsurj s), Nat.cast_pow, Nat.cast_ofNat]

private lemma exp_neg_mul_hammingNorm_eq_prod {m : ℕ} (β : ℝ) (s : Fin m → ZMod 2) :
    Real.exp (-β * (hammingNorm s : ℝ)) =
      ∏ i : Fin m, if s i = 0 then (1 : ℝ) else Real.exp (-β) := by
  rw [← TauCeti.sum_val_eq_hammingNorm, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (s i) with h | h <;> simp [h, ZMod.val_one]

private lemma gibbsPartition_of_isFullRank {m n : ℕ} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : IsFullRank H) (β : ℝ) :
    gibbsPartition H β = (2 : ℝ) ^ (n - m) * (1 + Real.exp (-β)) ^ m := by
  rw [gibbsPartition_def]; simp_rw [gibbsWeight_def]
  rw [sum_comp_mulVec_surj h.surjective_mulVecLin (fun s ↦ Real.exp (-β * (hammingNorm s : ℝ))),
    Fintype.card_fin, (isFullRank_iff H).mp h]
  congr 1; simp_rw [exp_neg_mul_hammingNorm_eq_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (z : ZMod 2) ↦ if z = 0 then (1 : ℝ) else Real.exp (-β)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_zmod2_real]; simp

variable {m n : ℕ}

/-- Product i.i.d. Bernoulli syndrome distribution at inverse temperature `β`. -/
noncomputable def bernoulliSyndromeProb (β : ℝ) (s : Fin m → ZMod 2) : ℝ :=
  ∏ i : Fin m, (if s i = 0 then (1 : ℝ) else Real.exp (-β)) / (1 + Real.exp (-β))

/-- Definitional equality for `bernoulliSyndromeProb`. -/
theorem bernoulliSyndromeProb_def (β : ℝ) (s : Fin m → ZMod 2) :
    bernoulliSyndromeProb β s =
      ∏ i : Fin m, (if s i = 0 then (1 : ℝ) else Real.exp (-β)) / (1 + Real.exp (-β)) := rfl

/-- The i.i.d. Bernoulli syndrome probabilities sum to `1`. -/
theorem sum_bernoulliSyndromeProb_eq_one (m : ℕ) (β : ℝ) :
    ∑ s : Fin m → ZMod 2, bernoulliSyndromeProb β s = 1 := by
  simp_rw [bernoulliSyndromeProb_def]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (z : ZMod 2) ↦
    (if z = 0 then (1 : ℝ) else Real.exp (-β)) / (1 + Real.exp (-β)))]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [sum_zmod2_real]; simp only [↓reduceIte, one_ne_zero]
  rw [← add_div, div_self (by positivity : (1 + Real.exp (-β)) ≠ 0)]

/-- Exact i.i.d. syndrome factorization of `gibbsProb` for full-rank `H` (`eq:app:syndrom_iid`). -/
theorem IsFullRank.gibbsProb_eq_prod_bernoulli {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (h : IsFullRank H) (β : ℝ) (x : Fin n → ZMod 2) :
    gibbsProb H β x =
      (2 : ℝ) ^ (-((n : ℤ) - (m : ℤ))) *
        ∏ i : Fin m, (if (H *ᵥ x) i = 0 then (1 : ℝ) else Real.exp (-β)) / (1 + Real.exp (-β)) := by
  rw [gibbsProb_def, gibbsWeight_def, exp_neg_mul_hammingNorm_eq_prod,
    gibbsPartition_of_isFullRank h β, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Int.ofNat_sub h.le_card, zpow_neg, zpow_natCast]; ring

/-- For full-rank `H`, `gibbsProb H β x` equals `bernoulliSyndromeProb β (H *ᵥ x) / |ker H|`. -/
theorem IsFullRank.gibbsProb_eq_bernoulliSyndromeProb_div_card_checkedBy
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H) (β : ℝ) (x : Fin n → ZMod 2) :
    gibbsProb H β x = bernoulliSyndromeProb β (H *ᵥ x) / (Nat.card H.checkedBy : ℝ) := by
  rw [h.gibbsProb_eq_prod_bernoulli β x, ← bernoulliSyndromeProb_def]
  have hcard : Nat.card H.checkedBy = 2 ^ (n - m) := by
    classical
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := H.checkedBy),
      ZMod.card, h.finrank_checkedBy]
  rw [hcard, ← Int.ofNat_sub h.le_card, zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_inv_mul]

/-- Sampling `s` from `bernoulliSyndromeProb β`, applying any right-inverse `solve` of `H *ᵥ ·`,
and adding a uniform codeword from `H.checkedBy` induces `gibbsProb H β` exactly. -/
theorem IsFullRank.sum_bernoulliSyndromeProb_pushforward_eq_gibbsProb
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (h : IsFullRank H) (β : ℝ)
    (solve : (Fin m → ZMod 2) → (Fin n → ZMod 2)) (hsolve : ∀ s, H *ᵥ solve s = s)
    (x : Fin n → ZMod 2) :
    ∑ s : Fin m → ZMod 2,
      ∑ c ∈ Finset.univ.filter (fun c : Fin n → ZMod 2 ↦ H *ᵥ c = 0),
        (if solve s + c = x then bernoulliSyndromeProb β s / (Nat.card H.checkedBy : ℝ) else 0) =
      gibbsProb H β x := by
  rw [h.gibbsProb_eq_bernoulliSyndromeProb_div_card_checkedBy β x, Finset.sum_eq_single (H *ᵥ x)]
  · rw [Finset.sum_eq_single (x - solve (H *ᵥ x))]
    · simp [add_sub_cancel]
    · intro c _ hc; simp [show solve (H *ᵥ x) + c ≠ x from fun heq ↦ hc (eq_sub_of_add_eq' heq)]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Matrix.mulVec_sub, hsolve, sub_self]⟩) hnot
  · intro s _ hs; refine Finset.sum_eq_zero fun c hc ↦ ?_
    simp [show solve s + c ≠ x from fun heq ↦ hs <| by
      have hmul := congrArg (H *ᵥ ·) heq
      rwa [Matrix.mulVec_add, hsolve, (Finset.mem_filter.mp hc).2, add_zero] at hmul]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

end GibbsSamplingNoRedundancies

/-! ### 2. Appendix G.2 & H.5: Symmetrized Local Codes and Tanner Equilibrium -/

section SymmetrizedTanner

/-- Symmetrized parity-check matrix formed by all nonzero `𝔽₂`-linear combinations of rows of
`H_L : Matrix (Fin m₀) (Fin s) (ZMod 2)`. -/
def symmetrizedMatrix {m₀ s : ℕ} (H_L : Matrix (Fin m₀) (Fin s) (ZMod 2)) :
    Matrix {c : Fin m₀ → ZMod 2 // c ≠ 0} (Fin s) (ZMod 2) :=
  Matrix.of fun c j ↦ (c.1 ᵥ* H_L) j

/-- Entry evaluation of `symmetrizedMatrix`. -/
@[simp]
theorem symmetrizedMatrix_apply {m₀ s : ℕ} (H_L : Matrix (Fin m₀) (Fin s) (ZMod 2))
    (c : {c : Fin m₀ → ZMod 2 // c ≠ 0}) (j : Fin s) :
    symmetrizedMatrix H_L c j = (c.1 ᵥ* H_L) j := rfl

/-- Evaluating `(symmetrizedMatrix H_L *ᵥ x) c` equals `c.1 ⬝ᵥ (H_L *ᵥ x)`. -/
theorem symmetrizedMatrix_mulVec_apply {m₀ s : ℕ} (H_L : Matrix (Fin m₀) (Fin s) (ZMod 2))
    (x : Fin s → ZMod 2) (c : {c : Fin m₀ → ZMod 2 // c ≠ 0}) :
    (symmetrizedMatrix H_L *ᵥ x) c = c.1 ⬝ᵥ (H_L *ᵥ x) :=
  (Matrix.dotProduct_mulVec c.1 H_L x).symm

/-- Exact energy of a symmetrized local code (`eq:symm-check`): `0` on `H_L.checkedBy`, and
`2 ^ (m₀ - 1)` on every non-codeword. -/
theorem hammingNorm_symmetrizedMatrix_mulVec {m₀ s : ℕ} (H_L : Matrix (Fin m₀) (Fin s) (ZMod 2))
    (x : Fin s → ZMod 2) [Decidable (x ∈ H_L.checkedBy)] :
    hammingNorm (symmetrizedMatrix H_L *ᵥ x) =
      if x ∈ H_L.checkedBy then 0 else 2 ^ (m₀ - 1) := by
  by_cases hx : x ∈ H_L.checkedBy
  · simp only [hx, ↓reduceIte, hammingNorm_eq_zero]
    ext c; rw [symmetrizedMatrix_mulVec_apply, Matrix.mem_checkedBy_iff.mp hx, dotProduct_zero]; rfl
  · simp only [hx, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m₀, (H_L *ᵥ x) i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact Matrix.mem_checkedBy_iff.not.mp hx (funext hall)
    have hm₀ : 0 < m₀ := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact i₀.elim0
    let u := H_L *ᵥ x; let e : Fin m₀ → ZMod 2 := Pi.single i₀ (1 : ZMod 2)
    have heu : e ⬝ᵥ u = 1 := by
      simp [e, u, dotProduct, Pi.single_apply, (zmod2_eq_zero_or_one _).resolve_left hi₀]
    have hsub : hammingNorm (symmetrizedMatrix H_L *ᵥ x) =
        #(Finset.univ.filter fun c : Fin m₀ → ZMod 2 ↦ c ⬝ᵥ u ≠ 0) := by
      rw [hammingNorm]
      refine Finset.card_bij (fun c _ ↦ c.1)
        (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← symmetrizedMatrix_mulVec_apply]; exact (Finset.mem_filter.mp hc).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun c hc ↦ ?_)
      have hc' := (Finset.mem_filter.mp hc).2
      exact ⟨⟨c, fun h0 ↦ by subst h0; simp at hc'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rwa [symmetrizedMatrix_mulVec_apply]⟩, rfl⟩
    have heq : #(Finset.univ.filter fun c : Fin m₀ → ZMod 2 ↦ c ⬝ᵥ u ≠ 0) =
        #(Finset.univ.filter fun c : Fin m₀ → ZMod 2 ↦ ¬ c ⬝ᵥ u ≠ 0) :=
      Finset.card_bij (fun c _ ↦ c + e)
        (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr <| by
          rw [add_dotProduct, heu,
            (zmod2_eq_zero_or_one (c ⬝ᵥ u)).resolve_left (Finset.mem_filter.mp hc).2]; decide⟩)
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun c hc ↦ ⟨c + e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [add_dotProduct, not_not.mp (Finset.mem_filter.mp hc).2, heu, zero_add]; decide⟩,
          funext fun j ↦ by simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]⟩)
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m₀ → ZMod 2))) (fun c : Fin m₀ → ZMod 2 ↦ c ⬝ᵥ u ≠ 0)
    have huniv : #(Finset.univ : Finset (Fin m₀ → ZMod 2)) = 2 ^ m₀ := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hpow : 2 ^ m₀ = 2 * 2 ^ (m₀ - 1) := by
      cases m₀ with | zero => omega | succ k => simp [pow_succ, mul_comm]
    rw [hsub]; omega

section TannerEnergy

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s m₀ : ℕ}

/-- Vertex-factored energy of a symmetrized Tanner code `T`. -/
def symmetrizedTannerEnergy (T : InformationTheory.TannerCode G s m₀)
    (x : G.edgeSet → ZMod 2) : ℕ :=
  ∑ v : V, if T.localMatrix *ᵥ T.localRestrict x v = 0 then 0 else 2 ^ (m₀ - 1)

/-- Definitional equality for `symmetrizedTannerEnergy`. -/
theorem symmetrizedTannerEnergy_def (T : InformationTheory.TannerCode G s m₀)
    (x : G.edgeSet → ZMod 2) :
    symmetrizedTannerEnergy T x =
      ∑ v : V, if T.localMatrix *ᵥ T.localRestrict x v = 0 then 0 else 2 ^ (m₀ - 1) := rfl

/-- Membership form of `symmetrizedTannerEnergy` using `T.localMatrix.checkedBy`. -/
theorem symmetrizedTannerEnergy_eq_sum_checkedBy (T : InformationTheory.TannerCode G s m₀)
    (x : G.edgeSet → ZMod 2) [DecidablePred (· ∈ T.localMatrix.checkedBy)] :
    symmetrizedTannerEnergy T x =
      ∑ v : V, if T.localRestrict x v ∈ T.localMatrix.checkedBy then 0 else 2 ^ (m₀ - 1) := by
  rw [symmetrizedTannerEnergy_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : T.localRestrict x v ∈ T.localMatrix.checkedBy
  · simp [hv, Matrix.mem_checkedBy_iff.mp hv]
  · simp [hv, Matrix.mem_checkedBy_iff.not.mp hv]

/-- `symmetrizedTannerEnergy` equals the sum of local symmetrized syndrome weights across `V`. -/
theorem symmetrizedTannerEnergy_eq_sum_hammingNorm (T : InformationTheory.TannerCode G s m₀)
    (x : G.edgeSet → ZMod 2) :
    symmetrizedTannerEnergy T x =
      ∑ v : V, hammingNorm (symmetrizedMatrix T.localMatrix *ᵥ T.localRestrict x v) := by
  classical
  rw [symmetrizedTannerEnergy_eq_sum_checkedBy]
  exact Finset.sum_congr rfl fun _ _ ↦ (hammingNorm_symmetrizedMatrix_mulVec ..).symm

private lemma handshaking_edgeSet [Fintype G.edgeSet] (hreg : G.IsRegularOfDegree s) :
    (Fintype.card V : ℝ) * (s : ℝ) = 2 * (Fintype.card G.edgeSet : ℝ) := by
  have hdeg := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = Fintype.card V * s := by simp [hreg.degree_eq]
  rw [hsum, @SimpleGraph.edgeFinset_card _ G G.fintypeEdgeSet] at hdeg
  have hcard : @Fintype.card G.edgeSet G.fintypeEdgeSet = Fintype.card G.edgeSet :=
    @Fintype.card_congr _ _ G.fintypeEdgeSet ‹_› (Equiv.refl _)
  rw [hcard] at hdeg; exact_mod_cast hdeg

end TannerEnergy

section TannerEquilibrium

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {s m₀ : ℕ}

/-- Partition function of the symmetrized Tanner code `T` at inverse temperature `β`. -/
noncomputable def symmetrizedTannerPartition (T : InformationTheory.TannerCode G s m₀)
    [Fintype G.edgeSet] (β : ℝ) : ℝ :=
  ∑ x : G.edgeSet → ZMod 2, Real.exp (-β * (symmetrizedTannerEnergy T x : ℝ))

/-- Definitional equality for `symmetrizedTannerPartition`. -/
theorem symmetrizedTannerPartition_def (T : InformationTheory.TannerCode G s m₀)
    [Fintype G.edgeSet] (β : ℝ) :
    symmetrizedTannerPartition T β =
      ∑ x : G.edgeSet → ZMod 2, Real.exp (-β * (symmetrizedTannerEnergy T x : ℝ)) := rfl

/-- The partition function of a symmetrized Tanner code is strictly positive. -/
theorem symmetrizedTannerPartition_pos (T : InformationTheory.TannerCode G s m₀)
    [Fintype G.edgeSet] (β : ℝ) : 0 < symmetrizedTannerPartition T β :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩

/-- Equilibrium mean energy of the symmetrized Tanner code `T` at inverse temperature `β`. -/
noncomputable def symmetrizedTannerMeanEnergy (T : InformationTheory.TannerCode G s m₀)
    [Fintype G.edgeSet] (β : ℝ) : ℝ :=
  (∑ x : G.edgeSet → ZMod 2,
      Real.exp (-β * (symmetrizedTannerEnergy T x : ℝ)) * (symmetrizedTannerEnergy T x : ℝ)) /
    symmetrizedTannerPartition T β

/-- Definitional equality for `symmetrizedTannerMeanEnergy`. -/
theorem symmetrizedTannerMeanEnergy_def (T : InformationTheory.TannerCode G s m₀)
    [Fintype G.edgeSet] (β : ℝ) :
    symmetrizedTannerMeanEnergy T β =
      (∑ x : G.edgeSet → ZMod 2,
          Real.exp (-β * (symmetrizedTannerEnergy T x : ℝ)) * (symmetrizedTannerEnergy T x : ℝ)) /
        symmetrizedTannerPartition T β := rfl

private lemma hasDerivAt_neg_log_symmetrizedTannerPartition
    (T : InformationTheory.TannerCode G s m₀) [Fintype G.edgeSet] (β : ℝ) :
    HasDerivAt (fun t ↦ -Real.log (symmetrizedTannerPartition T t))
      (symmetrizedTannerMeanEnergy T β) β := by
  have hZ : HasDerivAt (fun t ↦ symmetrizedTannerPartition T t)
      (∑ x : G.edgeSet → ZMod 2,
        Real.exp (-β * (symmetrizedTannerEnergy T x : ℝ)) * -(symmetrizedTannerEnergy T x : ℝ))
      β := by
    rw [show (fun t ↦ symmetrizedTannerPartition T t) =
      fun t ↦ ∑ x : G.edgeSet → ZMod 2, Real.exp (-t * (symmetrizedTannerEnergy T x : ℝ)) from
        funext fun t ↦ symmetrizedTannerPartition_def T t]
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * (symmetrizedTannerEnergy T x : ℝ))
        (-(symmetrizedTannerEnergy T x : ℝ)) β := by
      simpa using (hasDerivAt_id β).neg.mul_const (symmetrizedTannerEnergy T x : ℝ)
    exact hlin.exp
  convert (hZ.log (symmetrizedTannerPartition_pos T β).ne').neg using 1
  rw [symmetrizedTannerMeanEnergy_def]; simp_rw [mul_neg, Finset.sum_neg_distrib]; ring

/-- Exact partition function of a symmetrized Tanner code with full global parity-check rank
`Fintype.card V * m₀`. -/
theorem symmetrizedTanner_partition_eq (T : InformationTheory.TannerCode G s m₀)
    [Fintype G.edgeSet] (hfull : T.parityCheckMatrix.rank = Fintype.card V * m₀) (β : ℝ) :
    symmetrizedTannerPartition T β =
      (2 : ℝ) ^ (Fintype.card G.edgeSet - Fintype.card V * m₀) *
        (1 + ((2 ^ m₀ - 1 : ℕ) : ℝ) * Real.exp (-β * (2 ^ (m₀ - 1) : ℝ))) ^ Fintype.card V := by
  let J : ℝ := (2 ^ (m₀ - 1) : ℝ); let y : ℝ := Real.exp (-β * J)
  have hsurj : Function.Surjective T.parityCheckMatrix.mulVecLin := by
    rw [← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq
    change T.parityCheckMatrix.rank = _
    rw [hfull, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
  have hterm : ∀ x : G.edgeSet → ZMod 2, Real.exp (-β * (symmetrizedTannerEnergy T x : ℝ)) =
      ∏ v : V, if Function.curry (T.parityCheckMatrix *ᵥ x) v = 0 then (1 : ℝ) else y := fun x ↦ by
    rw [symmetrizedTannerEnergy_def, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [show Function.curry (T.parityCheckMatrix *ᵥ x) v = T.localMatrix *ᵥ T.localRestrict x v
      from funext fun i ↦ T.mulVec_parityCheckMatrix_apply x v i]
    split_ifs <;> simp [y, J]
  have hloc : ∑ u : Fin m₀ → ZMod 2, (if u = 0 then (1 : ℝ) else y) =
      1 + ((2 ^ m₀ - 1 : ℕ) : ℝ) * y := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m₀ → ZMod 2))]
    simp only [↓reduceIte]
    rw [Finset.sum_congr rfl (fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1] :
        ∀ u ∈ Finset.univ.erase (0 : Fin m₀ → ZMod 2), (if u = 0 then (1 : ℝ) else y) = y),
      Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [symmetrizedTannerPartition_def]; simp_rw [hterm]
  rw [sum_comp_mulVec_surj hsurj
    (fun σ : (V × Fin m₀) → ZMod 2 ↦ ∏ v : V, if Function.curry σ v = 0 then (1 : ℝ) else y),
    hfull]
  congr 1; rw [← Equiv.sum_comp (Equiv.curry V (Fin m₀) (ZMod 2)).symm]
  simp_rw [show ∀ τ : V → Fin m₀ → ZMod 2,
    ∏ v : V, (if Function.curry ((Equiv.curry V (Fin m₀) (ZMod 2)).symm τ) v = 0 then (1 : ℝ)
      else y) = ∏ v : V, if τ v = 0 then (1 : ℝ) else y from fun _ ↦ by simp]
  rw [← Fintype.prod_sum (fun (_ : V) (u : Fin m₀ → ZMod 2) ↦ if u = 0 then (1 : ℝ) else y),
    Finset.prod_const, Finset.card_univ, hloc]

/-- Exact equilibrium mean energy of a symmetrized Tanner code with full global parity-check rank
`Fintype.card V * m₀`. -/
theorem symmetrizedTanner_meanEnergy_eq (T : InformationTheory.TannerCode G s m₀)
    [Fintype G.edgeSet] (hfull : T.parityCheckMatrix.rank = Fintype.card V * m₀) (β : ℝ) :
    symmetrizedTannerMeanEnergy T β =
      (Fintype.card V : ℝ) * (2 ^ (m₀ - 1) : ℝ) *
        (((2 ^ m₀ - 1 : ℕ) : ℝ) * Real.exp (-β * (2 ^ (m₀ - 1) : ℝ)) /
          (1 + ((2 ^ m₀ - 1 : ℕ) : ℝ) * Real.exp (-β * (2 ^ (m₀ - 1) : ℝ)))) := by
  let J : ℝ := (2 ^ (m₀ - 1) : ℝ); let c : ℝ := ((2 ^ m₀ - 1 : ℕ) : ℝ)
  have hclosed : (fun t : ℝ ↦ -Real.log (symmetrizedTannerPartition T t)) = fun t : ℝ ↦
      -(((Fintype.card G.edgeSet - Fintype.card V * m₀ : ℕ) : ℝ) * Real.log 2 +
        (Fintype.card V : ℝ) * Real.log (1 + c * Real.exp (-t * J))) := by
    ext t; rw [symmetrizedTanner_partition_eq T hfull t,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hderiv : HasDerivAt (fun t : ℝ ↦ -Real.log (symmetrizedTannerPartition T t))
      ((Fintype.card V : ℝ) * J * (c * Real.exp (-β * J) / (1 + c * Real.exp (-β * J)))) β := by
    rw [hclosed]
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * J) (-J) β := by
      simpa using (hasDerivAt_id β).neg.mul_const J
    convert ((((hlin.exp.const_mul c).const_add 1).log (by positivity)).const_mul
      (Fintype.card V : ℝ)).const_add
      (((Fintype.card G.edgeSet - Fintype.card V * m₀ : ℕ) : ℝ) * Real.log 2) |>.neg using 1; ring
  exact (hasDerivAt_neg_log_symmetrizedTannerPartition T β).unique hderiv

/-- Exact equilibrium mean energy of a symmetrized Tanner code on an `s`-regular graph
(`eq:E-G`). -/
theorem symmetrizedTanner_meanEnergy_eq_of_isRegularOfDegree
    (T : InformationTheory.TannerCode G s m₀) [Fintype G.edgeSet]
    (hfull : T.parityCheckMatrix.rank = Fintype.card V * m₀)
    (hreg : G.IsRegularOfDegree s) (hs : 0 < s) (β : ℝ) :
    symmetrizedTannerMeanEnergy T β =
      (2 * (Fintype.card G.edgeSet : ℝ) / (s : ℝ)) * (2 ^ (m₀ - 1) : ℝ) *
        (((2 ^ m₀ - 1 : ℕ) : ℝ) * Real.exp (-β * (2 ^ (m₀ - 1) : ℝ)) /
          (1 + ((2 ^ m₀ - 1 : ℕ) : ℝ) * Real.exp (-β * (2 ^ (m₀ - 1) : ℝ)))) := by
  rw [symmetrizedTanner_meanEnergy_eq T hfull β,
    (eq_div_iff (Nat.cast_pos.mpr hs).ne').mpr (handshaking_edgeSet hreg)]

/-- Exact equilibrium energy density per edge spin of a symmetrized Tanner code on an `s`-regular
graph with `0 < m₀` and `0 < |E(G)|`. -/
theorem symmetrizedTanner_energyDensity_eq (T : InformationTheory.TannerCode G s m₀)
    [Fintype G.edgeSet] (hfull : T.parityCheckMatrix.rank = Fintype.card V * m₀)
    (hreg : G.IsRegularOfDegree s) (hs : 0 < s) (hm₀ : 0 < m₀) (hn : 0 < Fintype.card G.edgeSet)
    (β : ℝ) :
    symmetrizedTannerMeanEnergy T β / (Fintype.card G.edgeSet : ℝ) =
      ((2 ^ m₀ : ℝ) / (s : ℝ)) *
        (((2 ^ m₀ - 1 : ℕ) : ℝ) * Real.exp (-β * (2 ^ (m₀ - 1) : ℝ)) /
          (1 + ((2 ^ m₀ - 1 : ℕ) : ℝ) * Real.exp (-β * (2 ^ (m₀ - 1) : ℝ)))) := by
  rw [symmetrizedTanner_meanEnergy_eq_of_isRegularOfDegree T hfull hreg hs β]
  have hpow : (2 : ℝ) * (2 ^ (m₀ - 1) : ℝ) = (2 ^ m₀ : ℝ) := by
    cases m₀ with | zero => omega | succ k => simp [pow_succ, mul_comm]
  field_simp [(Nat.cast_pos.mpr hn).ne', (Nat.cast_pos.mpr hs).ne']; rw [← hpow]; ring

/-- Exact log-partition density `(1 / n) log Z_sym` of a symmetrized Tanner code on an `s`-regular
graph with full parity-check rank (`eq:f-para`). -/
theorem symmetrizedTanner_logPartitionDensity_eq (T : InformationTheory.TannerCode G s m₀)
    [Fintype G.edgeSet] (hfull : T.parityCheckMatrix.rank = Fintype.card V * m₀)
    (hreg : G.IsRegularOfDegree s) (hs : 0 < s) (hn : 0 < Fintype.card G.edgeSet) (β : ℝ) :
    (1 / (Fintype.card G.edgeSet : ℝ)) * Real.log (symmetrizedTannerPartition T β) =
      ((Fintype.card G.edgeSet - Fintype.card V * m₀ : ℕ) : ℝ) /
          (Fintype.card G.edgeSet : ℝ) * Real.log 2 +
        (2 / (s : ℝ)) *
          Real.log (1 + ((2 ^ m₀ - 1 : ℕ) : ℝ) * Real.exp (-β * (2 ^ (m₀ - 1) : ℝ))) := by
  rw [symmetrizedTanner_partition_eq T hfull β, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow,
    ← (div_eq_div_iff (Nat.cast_pos.mpr hn).ne' (Nat.cast_pos.mpr hs).ne').mpr
      (handshaking_edgeSet hreg)]
  ring

end TannerEquilibrium

section SymmetrizedLocalSyndrome

variable {V : Type*} [Fintype V]

/-- Product local non-redundant syndrome distribution for a symmetrized Tanner code at inverse
temperature `β` (`eq:app:p_syndrome_dependent`). -/
noncomputable def symmetrizedLocalSyndromeProb (m₀ : ℕ) (β : ℝ)
    (s : V → Fin m₀ → ZMod 2) : ℝ :=
  ∏ v : V, (if s v = 0 then (1 : ℝ) else Real.exp (-β * (2 ^ (m₀ - 1) : ℝ))) /
    (1 + ((2 ^ m₀ - 1 : ℕ) : ℝ) * Real.exp (-β * (2 ^ (m₀ - 1) : ℝ)))

/-- Definitional equality for `symmetrizedLocalSyndromeProb`. -/
theorem symmetrizedLocalSyndromeProb_def (m₀ : ℕ) (β : ℝ)
    (s : V → Fin m₀ → ZMod 2) :
    symmetrizedLocalSyndromeProb m₀ β s =
      ∏ v : V, (if s v = 0 then (1 : ℝ) else Real.exp (-β * (2 ^ (m₀ - 1) : ℝ))) /
        (1 + ((2 ^ m₀ - 1 : ℕ) : ℝ) * Real.exp (-β * (2 ^ (m₀ - 1) : ℝ))) := rfl

/-- The symmetrized local syndrome probabilities sum to `1`. -/
theorem sum_symmetrizedLocalSyndromeProb_eq_one [DecidableEq V] (m₀ : ℕ) (β : ℝ) :
    ∑ s : V → Fin m₀ → ZMod 2, symmetrizedLocalSyndromeProb m₀ β s = 1 := by
  let y : ℝ := Real.exp (-β * (2 ^ (m₀ - 1) : ℝ))
  simp_rw [symmetrizedLocalSyndromeProb_def]
  rw [← Fintype.prod_sum (fun (_ : V) (u : Fin m₀ → ZMod 2) ↦
    (if u = 0 then (1 : ℝ) else y) / (1 + ((2 ^ m₀ - 1 : ℕ) : ℝ) * y))]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [← Finset.sum_div,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m₀ → ZMod 2)),
    Finset.sum_congr rfl (fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1] :
      ∀ u ∈ Finset.univ.erase (0 : Fin m₀ → ZMod 2), (if u = 0 then (1 : ℝ) else y) = y),
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  simp only [↓reduceIte]; exact div_self (by positivity)

/-- Sampling `s` from `symmetrizedLocalSyndromeProb m₀ β`, applying any right-inverse `solve` of
`T.parityCheckMatrix *ᵥ ·`, and adding a uniform codeword from `T.parityCheckMatrix.checkedBy`
induces the symmetrized Tanner Gibbs distribution exactly. -/
theorem symmetrizedTanner_sum_localSyndromeProb_pushforward_eq_gibbsProb
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {s m₀ : ℕ}
    (T : InformationTheory.TannerCode G s m₀) [Fintype G.edgeSet]
    (hfull : T.parityCheckMatrix.rank = Fintype.card V * m₀) (β : ℝ)
    (solve : (V × Fin m₀ → ZMod 2) → (G.edgeSet → ZMod 2))
    (hsolve : ∀ s, T.parityCheckMatrix *ᵥ solve s = s) (x : G.edgeSet → ZMod 2) :
    ∑ s : V → Fin m₀ → ZMod 2,
      ∑ c ∈ Finset.univ.filter (fun c : G.edgeSet → ZMod 2 ↦ T.parityCheckMatrix *ᵥ c = 0),
        (if solve ((Equiv.curry V (Fin m₀) (ZMod 2)).symm s) + c = x then
          symmetrizedLocalSyndromeProb m₀ β s / (Nat.card T.parityCheckMatrix.checkedBy : ℝ)
        else 0) =
      Real.exp (-β * (symmetrizedTannerEnergy T x : ℝ)) / symmetrizedTannerPartition T β := by
  let e := Equiv.curry V (Fin m₀) (ZMod 2)
  let s₀ : V → Fin m₀ → ZMod 2 := Function.curry (T.parityCheckMatrix *ᵥ x)
  have he_s₀ : e.symm s₀ = T.parityCheckMatrix *ᵥ x := e.symm_apply_apply (T.parityCheckMatrix *ᵥ x)
  rw [Finset.sum_eq_single s₀]
  · rw [Finset.sum_eq_single (x - solve (e.symm s₀))]
    · rw [add_sub_cancel, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hcard : Nat.card T.parityCheckMatrix.checkedBy =
          2 ^ (Fintype.card G.edgeSet - Fintype.card V * m₀) := by
        classical
        rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
          Matrix.finrank_checkedBy, hfull]
      have hnum : (∏ v : V, if s₀ v = 0 then (1 : ℝ) else Real.exp (-β * (2 ^ (m₀ - 1) : ℝ))) =
          Real.exp (-β * (symmetrizedTannerEnergy T x : ℝ)) := by
        rw [symmetrizedTannerEnergy_def, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [show s₀ v = T.localMatrix *ᵥ T.localRestrict x v
          from funext fun i ↦ T.mulVec_parityCheckMatrix_apply x v i]; split_ifs <;> simp
      rw [symmetrizedLocalSyndromeProb_def, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, hnum, div_div, mul_comm _ (Nat.card T.parityCheckMatrix.checkedBy : ℝ),
        hcard, Nat.cast_pow, Nat.cast_ofNat, symmetrizedTanner_partition_eq T hfull β]
    · intro c _ hc; exact ite_eq_right_iff.mpr fun heq ↦ absurd (eq_sub_of_add_eq' heq) hc
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Matrix.mulVec_sub, hsolve, he_s₀, sub_self]⟩) hnot
  · intro s _ hs
    refine Finset.sum_eq_zero fun c hc ↦
      ite_eq_right_iff.mpr fun heq ↦ absurd (e.symm.injective ?_) hs
    have hmul := congrArg (T.parityCheckMatrix *ᵥ ·) heq
    rwa [Matrix.mulVec_add, hsolve, (Finset.mem_filter.mp hc).2, add_zero] at hmul
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

end SymmetrizedLocalSyndrome

end SymmetrizedTanner

/-! ### 3. Appendix G.3: Constant Redundancies and Global `ℤ/2ℤ` Even-Weight Symmetry -/

section ConstantRedundancies

variable {m n : ℕ}

/-- Every syndrome `s` in `LinearMap.range H.mulVecLin` has `2 ^ (n - H.rank)` preimages. -/
theorem card_fiber_mulVec_of_mem_range (H : Matrix (Fin m) (Fin n) (ZMod 2))
    {s : Fin m → ZMod 2} (hs : s ∈ LinearMap.range H.mulVecLin) :
    #(Finset.univ.filter fun x : Fin n → ZMod 2 ↦ H *ᵥ x = s) = 2 ^ (n - H.rank) := by
  simpa [Fintype.card_fin] using card_fiber_mulVec_general H hs

/-- The number of realizable syndromes in `LinearMap.range H.mulVecLin` is `2 ^ H.rank`. -/
theorem card_range_mulVecLin_eq (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Nat.card (LinearMap.range H.mulVecLin) = 2 ^ H.rank := by
  classical
  rw [Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range H.mulVecLin), ZMod.card]; rfl

/-- Fraction of realizable syndromes in `Fin m → ZMod 2`, equal to `2 ^ (H.rank - m)`. -/
theorem card_range_mulVecLin_div (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (Nat.card (LinearMap.range H.mulVecLin) : ℝ) / (2 : ℝ) ^ m =
      (2 : ℝ) ^ ((H.rank : ℤ) - (m : ℤ)) := by
  rw [card_range_mulVecLin_eq, Nat.cast_pow, Nat.cast_ofNat,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]

private lemma sum_zmod2_eq_zero_iff_even_hammingNorm {k : ℕ} (s : Fin k → ZMod 2) :
    (∑ i : Fin k, s i) = 0 ↔ Even (hammingNorm s) := by
  have hcast : (∑ i : Fin k, s i) = ((hammingNorm s : ℕ) : ZMod 2) := by
    rw [← TauCeti.sum_val_eq_hammingNorm, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (ZMod.natCast_zmod_val (s i)).symm
  rw [hcast, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- `(fun _ ↦ 1) ᵥ* H = 0` holds iff every column of `H` has even Hamming weight. -/
theorem vecMul_one_eq_zero_iff_even_hammingNorm_col (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (fun _ : Fin m ↦ (1 : ZMod 2)) ᵥ* H = 0 ↔ ∀ j : Fin n, Even (hammingNorm (H.col j)) := by
  rw [funext_iff]; refine forall_congr' fun j ↦ ?_
  change (∑ i : Fin m, (1 : ZMod 2) * H i j) = 0 ↔ Even (hammingNorm (H.col j))
  simp_rw [one_mul]; exact sum_zmod2_eq_zero_iff_even_hammingNorm (H.col j)

/-- Under a single global parity redundancy (`H.rank = m - 1`, `(fun _ ↦ 1) ᵥ* H = 0`), a
syndrome `s` lies in `LinearMap.range H.mulVecLin` iff `hammingNorm s` is even. -/
theorem mem_range_iff_even_hammingNorm_of_even_cols (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (hm : 0 < m) (hrank : H.rank = m - 1)
    (heven : (fun _ : Fin m ↦ (1 : ZMod 2)) ᵥ* H = 0) (s : Fin m → ZMod 2) :
    s ∈ LinearMap.range H.mulVecLin ↔ Even (hammingNorm s) := by
  let φ : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v ↦ ∑ i : Fin m, v i, map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hle : LinearMap.range H.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]
    change ∑ i : Fin m, (H *ᵥ x) i = 0
    rw [show (∑ i : Fin m, (H *ᵥ x) i) = (fun _ : Fin m ↦ (1 : ZMod 2)) ⬝ᵥ (H *ᵥ x) by
      simp [dotProduct], Matrix.dotProduct_mulVec, heven, zero_dotProduct]
  have hφ_surj : Function.Surjective φ := fun a ↦
    ⟨Pi.single ⟨0, hm⟩ a, by change ∑ i : Fin m, Pi.single (⟨0, hm⟩ : Fin m) a i = a; simp⟩
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) = m - 1 := by
    have hrn := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrn; omega
  rw [Submodule.eq_of_le_of_finrank_eq hle (by change H.rank = _; rw [hrank, hker_dim]),
    LinearMap.mem_ker]
  exact sum_zmod2_eq_zero_iff_even_hammingNorm s

/-- Syndrome distribution obtained by postselecting i.i.d. Boltzmann syndrome weights onto
`LinearMap.range H.mulVecLin`. -/
noncomputable def postselectedSyndromeProb (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (s : Fin m → ZMod 2) : ℝ := by
  classical
  exact if s ∈ LinearMap.range H.mulVecLin then
    Real.exp (-β * (hammingNorm s : ℝ)) /
      (∑ s' ∈ Finset.univ.filter (fun s' : Fin m → ZMod 2 ↦ s' ∈ LinearMap.range H.mulVecLin),
        Real.exp (-β * (hammingNorm s' : ℝ)))
  else 0

/-- Definitional equality for `postselectedSyndromeProb`. -/
theorem postselectedSyndromeProb_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (s : Fin m → ZMod 2) :
    postselectedSyndromeProb H β s =
      by classical
         exact if s ∈ LinearMap.range H.mulVecLin then
           Real.exp (-β * (hammingNorm s : ℝ)) /
             (∑ s' ∈ Finset.univ.filter
               (fun s' : Fin m → ZMod 2 ↦ s' ∈ LinearMap.range H.mulVecLin),
               Real.exp (-β * (hammingNorm s' : ℝ)))
         else 0 := rfl

/-- The postselected syndrome probabilities over `Fin m → ZMod 2` sum to `1`. -/
theorem sum_postselectedSyndromeProb_eq_one (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ) :
    ∑ s : Fin m → ZMod 2, postselectedSyndromeProb H β s = 1 := by
  classical
  simp_rw [postselectedSyndromeProb_def]; rw [← Finset.sum_filter, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ⟨0, map_zero _⟩⟩⟩).ne'

/-- Sampling `s` from `postselectedSyndromeProb H β`, applying any right-inverse `solve` on
`LinearMap.range H.mulVecLin`, and adding a uniform codeword from `H.checkedBy` induces
`gibbsProb H β` exactly for arbitrary parity-check matrices `H`. -/
theorem sum_postselectedSyndromeProb_pushforward_eq_gibbsProb
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (β : ℝ)
    (solve : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (hsolve : ∀ s ∈ LinearMap.range H.mulVecLin, H *ᵥ solve s = s) (x : Fin n → ZMod 2) :
    ∑ s : Fin m → ZMod 2,
      ∑ c ∈ Finset.univ.filter (fun c : Fin n → ZMod 2 ↦ H *ᵥ c = 0),
        (if solve s + c = x then postselectedSyndromeProb H β s / (Nat.card H.checkedBy : ℝ)
        else 0) =
      gibbsProb H β x := by
  classical
  have hx_mem : H *ᵥ x ∈ LinearMap.range H.mulVecLin := ⟨x, rfl⟩
  rw [Finset.sum_eq_single (H *ᵥ x)]
  · rw [Finset.sum_eq_single (x - solve (H *ᵥ x))]
    · rw [add_sub_cancel, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hcard : Nat.card H.checkedBy = 2 ^ (n - H.rank) := by
        rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
          Matrix.finrank_checkedBy, Fintype.card_fin]
      have hpart : gibbsPartition H β = (Nat.card H.checkedBy : ℝ) *
          ∑ s' ∈ Finset.univ.filter (fun s' : Fin m → ZMod 2 ↦ s' ∈ LinearMap.range H.mulVecLin),
            Real.exp (-β * (hammingNorm s' : ℝ)) := by
        simp only [gibbsPartition_def, gibbsWeight_def]
        rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (g := (H *ᵥ ·)),
          Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        split_ifs with hs'
        · rw [Finset.sum_congr rfl fun _ hy ↦ by rw [(Finset.mem_filter.mp hy).2],
            Finset.sum_const, nsmul_eq_mul, card_fiber_mulVec_of_mem_range H hs', hcard]
        · exact (Finset.sum_eq_zero fun y hy ↦ absurd ⟨y, (Finset.mem_filter.mp hy).2⟩ hs').trans
            (mul_zero _).symm
      rw [postselectedSyndromeProb_def, ite_eq_left_iff.mpr fun h ↦ absurd hx_mem h, div_div,
        mul_comm _ (Nat.card H.checkedBy : ℝ), ← hpart, gibbsProb_def, gibbsWeight_def]
    · intro c _ hc; exact ite_eq_right_iff.mpr fun heq ↦ absurd (eq_sub_of_add_eq' heq) hc
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Matrix.mulVec_sub, hsolve (H *ᵥ x) hx_mem, sub_self]⟩) hnot
  · intro s _ hs
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    by_cases hmem : s ∈ LinearMap.range H.mulVecLin
    · refine ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hs
      have hmul := congrArg (H *ᵥ ·) heq
      rwa [Matrix.mulVec_add, hsolve s hmem, (Finset.mem_filter.mp hc).2, add_zero] at hmul
    · simp [postselectedSyndromeProb_def, hmem]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

end ConstantRedundancies

end Papers.arxiv_2507_13342
