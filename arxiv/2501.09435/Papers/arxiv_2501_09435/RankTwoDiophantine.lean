module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhichao Chen, Zixu Li, "A cluster theory
   approach from mutation invariants to Diophantine equations", arXiv:2501.09435,
   https://arxiv.org/abs/2501.09435v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09435.RankTwoA1A1Reductivity
public import Papers.arxiv_2501_09435.RankTwoPrefixReductivity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-Two Finite-Type Diophantine Equations and Sharp Classifications

Formalizes Section 4 of Chen--Li (`arXiv:2501.09435`) under standard Lean axioms:
Theorem 4.5 / 1.2 (`A₂`, `B₂`, `G₂`), sharp `A₁ × A₁` classification, and sharp Corollary 4.6.
Concrete Section 4(1)--(4) equations, Remark 4.8 (`A(2, -2)` and `A(1, -4)`), and
`README.md#formalization-notes`
counterexamples live in `RankTwoAffineAndErrata.lean`.

## Main declarations

- `Papers.«arxiv-2501.09435».finiteTypeInvariantLaurent`,
  `Papers.«arxiv-2501.09435».seedEval_finiteTypeInvariantLaurent_eq`,
  `Papers.«arxiv-2501.09435».not_isConstRatFun_of_isReductiveLaurent`,
  `Papers.«arxiv-2501.09435».isLaurentMutationInvariant_a2`,
  `Papers.«arxiv-2501.09435».isLaurentMutationInvariant_b2`,
  `Papers.«arxiv-2501.09435».isLaurentMutationInvariant_g2`,
  `Papers.«arxiv-2501.09435».isLaurentMutationInvariant_a1a1_iff`
- `Papers.«arxiv-2501.09435».isReductiveLaurent_a2`,
  `Papers.«arxiv-2501.09435».isReductiveLaurent_b2`,
  `Papers.«arxiv-2501.09435».isReductiveLaurent_g2`
- `Papers.«arxiv-2501.09435».finite_pos_solutions_a2`,
  `Papers.«arxiv-2501.09435».finite_pos_solutions_b2`,
  `Papers.«arxiv-2501.09435».finite_pos_solutions_g2`
- `Papers.«arxiv-2501.09435».isReductiveLaurent_a1a1_iff_not_isConst`,
  `Papers.«arxiv-2501.09435».finite_pos_solutions_a1a1_iff`
- `Papers.«arxiv-2501.09435».min_le_floor_of_a2_eq`,
  `Papers.«arxiv-2501.09435».min_le_floor_of_b2_eq`,
  `Papers.«arxiv-2501.09435».min_le_floor_of_g2_eq`,
  `Papers.«arxiv-2501.09435».min_le_floor_of_a1a1_eq`

## Formalization notes

See `README.md#formalization-notes` for Theorem 4.5 on reducible type `A₁ × A₁` and
Corollary 4.6 over `ℚ_{≥ 0}`.
-/

public section

namespace Papers.arxiv_2501_09435

/-! ### 1. Finite-Type Laurent Invariants -/

section FiniteTypeInvariant

private lemma algHom_aeval {R A B σ : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (g : σ → A) (p : MvPolynomial σ R) :
    f (MvPolynomial.aeval g p) = MvPolynomial.aeval (f ∘ g) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Evaluates a symmetric polynomial `Φ` at `F(cᵢ)` across a rank-2 Laurent cluster table. -/
noncomputable def finiteTypeInvariantLaurent {m : ℕ}
    (table : Fin m → LaurentPoly2 × LaurentPoly2)
    (Φ : MvPolynomial (Fin m) ℚ) (F : MvPolynomial (Fin 2) ℚ) : LaurentPoly2 :=
  MvPolynomial.aeval (fun i : Fin m ↦ eval2Laurent F (table i)) Φ

theorem finiteTypeInvariantLaurent_def {m : ℕ} :
    (finiteTypeInvariantLaurent :
      (Fin m → LaurentPoly2 × LaurentPoly2) →
        MvPolynomial (Fin m) ℚ → MvPolynomial (Fin 2) ℚ → LaurentPoly2) =
      fun table Φ F ↦ MvPolynomial.aeval (fun i : Fin m ↦ eval2Laurent F (table i)) Φ := by rfl

@[simp, grind =] theorem finiteTypeInvariantLaurent_apply {m : ℕ}
    (table : Fin m → LaurentPoly2 × LaurentPoly2)
    (Φ : MvPolynomial (Fin m) ℚ) (F : MvPolynomial (Fin 2) ℚ) :
    finiteTypeInvariantLaurent table Φ F =
      MvPolynomial.aeval (fun i : Fin m ↦ eval2Laurent F (table i)) Φ := by rfl

theorem isNonnegLaurent_finiteTypeInvariantLaurent {m : ℕ}
    {table : Fin m → LaurentPoly2 × LaurentPoly2}
    (htab : ∀ i : Fin m, IsNonnegLaurent (table i).1 ∧ IsNonnegLaurent (table i).2)
    {Φ : MvPolynomial (Fin m) ℚ} (hΦnn : ∀ s, 0 ≤ Φ.coeff s)
    {F : MvPolynomial (Fin 2) ℚ} (hfnn : ∀ s, 0 ≤ F.coeff s) :
    IsNonnegLaurent (finiteTypeInvariantLaurent table Φ F) := by
  rw [finiteTypeInvariantLaurent_apply, Φ.as_sum, map_sum]
  refine isNonnegLaurent_sum _ _ fun s _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  exact (isNonnegLaurent_C (hΦnn s)).mul (isNonnegLaurent_prod _ _ fun i _ ↦
    (isNonnegLaurent_eval2Laurent hfnn (htab i).1 (htab i).2).pow _)

theorem laurentToRatFun_finiteTypeInvariantLaurent {m : ℕ}
    (table : Fin m → LaurentPoly2 × LaurentPoly2)
    (Φ : MvPolynomial (Fin m) ℚ) (F : MvPolynomial (Fin 2) ℚ) :
    laurentToRatFun (finiteTypeInvariantLaurent table Φ F) =
      MvPolynomial.aeval (fun i : Fin m ↦ MvPolynomial.aeval (fun j : Fin 2 ↦
        if j = 0 then laurentToRatFun (table i).1 else laurentToRatFun (table i).2) F) Φ := by
  rw [finiteTypeInvariantLaurent_apply, algHom_aeval]
  exact congrArg (MvPolynomial.aeval · Φ)
    (funext fun i ↦ laurentToRatFun_eval2Laurent F (table i))

theorem laurentToRatFun_finiteTypeInvariantLaurent_seedEval {m : ℕ}
    {B : Matrix (Fin 2) (Fin 2) ℤ} (hdiag : ∀ w i, matrixMutateWord B w i i = 0)
    (table : Fin m → LaurentPoly2 × LaurentPoly2)
    (hmatch : ∀ i : Fin m, (laurentToRatFun (table i).1, laurentToRatFun (table i).2) =
      (seedEval hdiag (altWord i.val) (ratVar 0), seedEval hdiag (altWord i.val) (ratVar 1)))
    (Φ : MvPolynomial (Fin m) ℚ) (F : MvPolynomial (Fin 2) ℚ) :
    laurentToRatFun (finiteTypeInvariantLaurent table Φ F) =
      MvPolynomial.aeval (fun i : Fin m ↦ seedEval hdiag (altWord i.val)
        (algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) F)) Φ := by
  rw [laurentToRatFun_finiteTypeInvariantLaurent]
  have hF : algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) F =
      MvPolynomial.aeval (ratVar : Fin 2 → RatFun 2) F := DFunLike.congr_fun
    (by ext j; simp [ratVar_def] : IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ)
      (RatFun 2) = MvPolynomial.aeval (ratVar : Fin 2 → RatFun 2)) F
  refine congrArg (MvPolynomial.aeval · Φ) (funext fun i ↦ ?_)
  rw [hF]; change _ = (seedEval hdiag (altWord i.val)).toAlgHom (MvPolynomial.aeval ratVar F)
  rw [algHom_aeval]; refine congrArg (MvPolynomial.aeval · F) (funext fun j ↦ ?_)
  fin_cases j <;> [exact (Prod.mk.inj (hmatch i)).1; exact (Prod.mk.inj (hmatch i)).2]

theorem laurentEval_finiteTypeInvariantLaurent {m : ℕ}
    (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (table : Fin m → LaurentPoly2 × LaurentPoly2)
    (Φ : MvPolynomial (Fin m) ℚ) (F : MvPolynomial (Fin 2) ℚ) :
    laurentEval a b ha hb (finiteTypeInvariantLaurent table Φ F) = MvPolynomial.eval
      (fun i : Fin m ↦ laurentEval a b ha hb (eval2Laurent F (table i))) Φ := by
  rw [finiteTypeInvariantLaurent_apply, algHom_aeval]; rfl

end FiniteTypeInvariant

/-! ### 2. Step 2 Reductivity for Types `A₂`, `B₂`, and `G₂` -/

section StepTwoIrreducible

private lemma exists_nonzero_coeff {ι : Type*} (P : MvPolynomial ι ℚ)
    (hnc : ∀ c : ℚ, P ≠ MvPolynomial.C c) : ∃ s ∈ P.support, s ≠ 0 := by
  classical
  by_contra hn; push Not at hn; apply hnc (P.coeff 0); ext t; rw [MvPolynomial.coeff_C]
  split_ifs with ht0
  · rw [← ht0]
  · by_contra hne; exact Ne.symm ht0 (hn t (MvPolynomial.mem_support_iff.mpr hne))

private lemma mvPoly_split_monomial {ι : Type*} {P : MvPolynomial ι ℚ}
    (hP : ∀ t, 0 ≤ P.coeff t) (s : ι →₀ ℕ) :
    P = MvPolynomial.monomial s (P.coeff s) + (P - MvPolynomial.monomial s (P.coeff s)) ∧
      ∀ t, 0 ≤ (P - MvPolynomial.monomial s (P.coeff s)).coeff t := by
  classical
  refine ⟨by simp, fun t ↦ ?_⟩
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial]
  split_ifs with hts
  · subst hts; simp
  · simp [hP t]

private lemma finiteTypeInvariantLaurent_monomial {m : ℕ}
    (tab : Fin m → LaurentPoly2 × LaurentPoly2) (s : Fin m →₀ ℕ) (c : ℚ)
    (F : MvPolynomial (Fin 2) ℚ) :
    finiteTypeInvariantLaurent tab (MvPolynomial.monomial s c) F =
      c • (∏ i : Fin m, eval2Laurent F (tab i) ^ s i) := by
  rw [finiteTypeInvariantLaurent_apply, MvPolynomial.aeval_monomial,
    Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Algebra.smul_def]

private lemma split_monomial_reductive {m : ℕ} (tab : Fin m → LaurentPoly2 × LaurentPoly2)
    (htab : ∀ i : Fin m, IsNonnegLaurent (tab i).1 ∧ IsNonnegLaurent (tab i).2)
    {Φ : MvPolynomial (Fin m) ℚ} (hΦnn : ∀ t, 0 ≤ Φ.coeff t) {s : Fin m →₀ ℕ}
    (hs : s ∈ Φ.support) {F : MvPolynomial (Fin 2) ℚ} (hfnn : ∀ t, 0 ≤ F.coeff t)
    (hred : IsReductiveLaurent (∏ i : Fin m, eval2Laurent F (tab i) ^ s i)) :
    IsReductiveLaurent (finiteTypeInvariantLaurent tab Φ F) := by
  have hc : 0 < Φ.coeff s := lt_of_le_of_ne (hΦnn s) (MvPolynomial.mem_support_iff.mp hs).symm
  obtain ⟨hΦ_eq, hΦ'nn⟩ := mvPoly_split_monomial hΦnn s
  have hTeq : finiteTypeInvariantLaurent tab Φ F =
      finiteTypeInvariantLaurent tab (MvPolynomial.monomial s (Φ.coeff s)) F +
        finiteTypeInvariantLaurent tab (Φ - MvPolynomial.monomial s (Φ.coeff s)) F := by
    simp only [finiteTypeInvariantLaurent_apply]; conv_lhs => rw [hΦ_eq, map_add]
  rw [hTeq, finiteTypeInvariantLaurent_monomial]
  exact (hred.smul hc).add_nonneg (isNonnegLaurent_finiteTypeInvariantLaurent htab hΦ'nn hfnn)

private lemma permMonomial_props {m : ℕ} {Φ : MvPolynomial (Fin m) ℚ}
    (hΦsym : MvPolynomial.IsSymmetric Φ) (π : Equiv.Perm (Fin m)) (s : Fin m →₀ ℕ) :
    Φ.coeff (s.embDomain π.toEmbedding) = Φ.coeff s ∧
      ∀ i : Fin m, (s.embDomain π.toEmbedding) (π i) = s i := by
  have hren := MvPolynomial.coeff_rename_embDomain π.toEmbedding Φ s
  simp only [Equiv.coe_toEmbedding] at hren; rw [hΦsym π] at hren
  refine ⟨hren, fun i ↦ ?_⟩
  rw [Finsupp.embDomain_apply]; split_ifs with hex
  · exact congrArg s (π.injective hex.choose_spec)
  · exact (hex ⟨i, rfl⟩).elim

private lemma exists_antitone_monomial_of_isSymmetric {m : ℕ}
    {Φ : MvPolynomial (Fin m) ℚ} (hΦsym : MvPolynomial.IsSymmetric Φ)
    {seq : Fin m → Fin m} (hbij : Function.Bijective seq) {s : Fin m →₀ ℕ}
    (hs : s ∈ Φ.support) :
    ∃ s' ∈ Φ.support, Antitone (fun i : Fin m ↦ s' (seq i)) ∧
      (s ≠ 0 → s' ≠ 0) ∧ ((∃ i j : Fin m, s i ≠ s j) → ∃ i j : Fin m, s' i ≠ s' j) := by
  let e := Equiv.ofBijective seq hbij
  let τ : Equiv.Perm (Fin m) := Tuple.sortDesc fun i ↦ s (seq i)
  let π : Equiv.Perm (Fin m) := (e.symm.trans (τ.trans e)).symm
  let s' : Fin m →₀ ℕ := s.embDomain π.toEmbedding
  obtain ⟨hcoeff, hval⟩ := permMonomial_props hΦsym π s
  have hcoeff' : Φ.coeff s' = Φ.coeff s := hcoeff
  have hval' : ∀ i : Fin m, s' (π i) = s i := hval
  have hseq (i : Fin m) : s' (seq i) = s (seq (τ i)) := by
    have hp : π (e (τ i)) = seq i := by simp [π, e]
    rw [← hp, hval']; rfl
  refine ⟨s', by rwa [MvPolynomial.mem_support_iff, hcoeff', ← MvPolynomial.mem_support_iff],
    fun i j hij ↦ ?_, fun h0 hs0 ↦ h0 ?_, fun ⟨i, j, hij⟩ ↦ ⟨π i, π j, fun heq ↦ hij ?_⟩⟩
  · dsimp only; rw [hseq i, hseq j]
    simpa only [Function.comp_apply] using Tuple.antitone_sortDesc (fun k ↦ s (seq k)) hij
  · ext k; have hk := hval' k; rw [hs0] at hk; exact hk.symm
  · change s' (π i) = s' (π j) at heq; rwa [hval', hval'] at heq

private def prefixDiff {m : ℕ} (α : Fin m → ℕ) (k : Fin m) : ℕ :=
  if h : k.val + 1 < m then α k - α ⟨k.val + 1, h⟩ else α k

private lemma prod_pow_eq_prod_prefix_pow :
    ∀ {m : ℕ} (Q : Fin m → LaurentPoly2) (α : Fin m → ℕ), Antitone α →
      (∏ j : Fin m, Q j ^ α j) =
        ∏ k : Fin m, (∏ j : Fin (k.val + 1), Q (Fin.castLE k.isLt j)) ^ prefixDiff α k
  | 0, _, _, _ => by simp
  | n + 1, Q, α, hα => by
    let last : Fin (n + 1) := Fin.last n
    have hsplit : (∏ i : Fin (n + 1), Q i ^ α i) =
        (∏ j : Fin n, Q j.castSucc ^ (α j.castSucc - α last)) *
          (∏ i : Fin (n + 1), Q i) ^ α last := by
      rw [Fin.prod_univ_castSucc (f := fun i ↦ Q i ^ α i), Fin.prod_univ_castSucc (f := Q),
        mul_pow, ← mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← pow_add, Nat.sub_add_cancel (hα (Fin.le_last i.castSucc))]
    have hih := prod_pow_eq_prod_prefix_pow (fun j : Fin n ↦ Q j.castSucc)
      (fun j : Fin n ↦ α j.castSucc - α last) fun i j hij ↦
      Nat.sub_le_sub_right (hα (Fin.castSucc_le_castSucc_iff.mpr hij)) _
    have hdiff (k : Fin n) : prefixDiff (fun j : Fin n ↦ α j.castSucc - α last) k =
        prefixDiff α k.castSucc := by
      simp only [prefixDiff, Fin.val_castSucc]; split_ifs with h1 h2 h2
      · have hle1 : α last ≤ α ⟨k.val + 1, h2⟩ := hα (Fin.le_last _)
        have hle2 : α ⟨k.val + 1, h2⟩ ≤ α k.castSucc :=
          hα (Fin.mk_le_mk.mpr (Nat.le_succ k.val))
        have h12 : (⟨k.val + 1, h1⟩ : Fin n).castSucc = ⟨k.val + 1, h2⟩ := rfl
        rw [h12]; omega
      · omega
      · rw [show (⟨k.val + 1, h2⟩ : Fin (n + 1)) = last from Fin.ext (by dsimp [last]; omega)]
      · omega
    have hlast : prefixDiff α last = α last := by simp [prefixDiff, last, Fin.val_last]
    rw [hsplit, hih]; conv_rhs => rw [Fin.prod_univ_castSucc, hlast]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [hdiff k]; rfl

private lemma isReductiveLaurent_prod_of_hasNonnegTerm {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPoly2) (hnn : ∀ i ∈ s, IsNonnegLaurent (f i))
    (hterm : ∀ i ∈ s, ∃ p ∈ (f i).coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hred : IsReductiveLaurent (f i₀)) :
    IsReductiveLaurent (∏ i ∈ s, f i) := by
  classical
  have hrem : IsNonnegLaurent (∏ i ∈ s.erase i₀, f i) ∧
      ∃ p ∈ (∏ i ∈ s.erase i₀, f i).coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    refine Finset.prod_induction f
      (fun x ↦ IsNonnegLaurent x ∧ ∃ p ∈ x.coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2)
      (fun _ _ ⟨ha, p₁, hp₁, h1a, h1b⟩ ⟨hb, p₂, hp₂, h2a, h2b⟩ ↦ ⟨ha.mul hb, p₁ + p₂,
        ha.mem_support_mul hb hp₁ hp₂, _root_.add_nonneg h1a h2a, _root_.add_nonneg h1b h2b⟩)
      ⟨isNonnegLaurent_one, (0, 0), by simp [← lmon_zero_zero], le_rfl, le_rfl⟩
      fun i hi ↦ ⟨hnn i (Finset.mem_of_mem_erase hi), hterm i (Finset.mem_of_mem_erase hi)⟩
  rw [← Finset.mul_prod_erase s f hi₀]
  exact hred.mul_nonneg_of_hasNonnegTerm hrem.1 hrem.2

private lemma exists_prefixDiff_pos {m : ℕ} {α : Fin m → ℕ} (hne : α ≠ 0) :
    ∃ k : Fin m, 0 < prefixDiff α k := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ α i ≠ 0)
  have hS : S.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    exact hne (funext fun i ↦ by_contra fun hi ↦
      Finset.notMem_empty i (h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
  let k := S.max' hS
  have hk : 0 < α k := Nat.pos_of_ne_zero (Finset.mem_filter.mp (S.max'_mem hS)).2
  refine ⟨k, ?_⟩; dsimp only [prefixDiff]; split_ifs with hlt
  · have h0 : α ⟨k.val + 1, hlt⟩ = 0 := by_contra fun hne' ↦
      Nat.not_succ_le_self k.val (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩))
    omega
  · exact hk

private theorem isReductiveLaurent_of_prefixes {m : ℕ}
    (table : Fin m → LaurentPoly2 × LaurentPoly2) (seq : Fin m → Fin m)
    (htab : ∀ i : Fin m, IsNonnegLaurent (table i).1 ∧ IsNonnegLaurent (table i).2)
    (hbij : Function.Bijective seq) {Φ : MvPolynomial (Fin m) ℚ} (hΦnn : ∀ s, 0 ≤ Φ.coeff s)
    (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c) (hΦsym : MvPolynomial.IsSymmetric Φ)
    {F : MvPolynomial (Fin 2) ℚ} (hfnn : ∀ s, 0 ≤ F.coeff s)
    (hpref : ∀ (k : ℕ) (_ : 1 ≤ k) (hkm : k ≤ m),
      IsReductiveLaurent (∏ j : Fin k, eval2Laurent F (table (seq (Fin.castLE hkm j))))) :
    IsReductiveLaurent (finiteTypeInvariantLaurent table Φ F) := by
  obtain ⟨s, hs, hsne⟩ := exists_nonzero_coeff Φ hΦnc
  obtain ⟨s', hs', hanti, hs'ne, _⟩ := exists_antitone_monomial_of_isSymmetric hΦsym hbij hs
  refine split_monomial_reductive table htab hΦnn hs' hfnn ?_
  let Q : Fin m → LaurentPoly2 := fun i ↦ eval2Laurent F (table (seq i))
  rw [((Equiv.ofBijective seq hbij).prod_comp (fun i ↦ eval2Laurent F (table i) ^ s' i)).symm]
  change IsReductiveLaurent (∏ i : Fin m, Q i ^ s' (seq i))
  rw [prod_pow_eq_prod_prefix_pow Q (fun i ↦ s' (seq i)) hanti]
  obtain ⟨k₀, hk₀⟩ := exists_prefixDiff_pos fun h0 ↦ hs'ne hsne
    (by ext x; obtain ⟨y, rfl⟩ := hbij.2 x; exact congrFun h0 y)
  refine isReductiveLaurent_prod_of_hasNonnegTerm Finset.univ
    (fun k : Fin m ↦ (∏ j : Fin (k.val + 1), Q (Fin.castLE k.isLt j)) ^
      prefixDiff (fun i ↦ s' (seq i)) k)
    (fun k _ ↦ (isNonnegLaurent_prod _ _ fun j _ ↦
      isNonnegLaurent_eval2Laurent hfnn (htab _).1 (htab _).2).pow _)
    (fun k _ ↦ ?_) (Finset.mem_univ k₀) ((hpref (k₀.val + 1) (Nat.succ_pos _) k₀.isLt).pow _ hk₀)
  rcases Nat.eq_zero_or_pos (prefixDiff (fun i ↦ s' (seq i)) k) with hz | hpos
  · rw [hz, pow_zero]; exact ⟨(0, 0), by simp [← lmon_zero_zero], le_rfl, le_rfl⟩
  · obtain ⟨_, p, hp, hp1, hp2, _⟩ :=
      (isReductiveLaurent_iff _).mp ((hpref (k.val + 1) (Nat.succ_pos _) k.isLt).pow _ hpos)
    exact ⟨p, hp, hp1, hp2⟩

/-- **Theorem 4.5 Step 2 (`A₂`)**: symmetric non-constant non-negative `A₂`-invariants are
reductive. -/
theorem isReductiveLaurent_a2 {Φ : MvPolynomial (Fin 10) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c) :
    IsReductiveLaurent (finiteTypeInvariantLaurent a2LaurentClusters Φ F) :=
  isReductiveLaurent_of_prefixes a2LaurentClusters a2ClusterSeq a2LaurentClusters_isNonneg
    a2ClusterSeq_bijective hΦnn hΦnc hΦsym hfnn
    (a2_prefix_eval2Laurent_isReductiveLaurent hfnn hfnc)

/-- **Theorem 4.5 Step 2 (`B₂`)**: symmetric non-constant non-negative `B₂`-invariants are
reductive. -/
theorem isReductiveLaurent_b2 {Φ : MvPolynomial (Fin 6) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c) :
    IsReductiveLaurent (finiteTypeInvariantLaurent b2LaurentClusters Φ F) :=
  isReductiveLaurent_of_prefixes b2LaurentClusters b2ClusterSeq b2LaurentClusters_isNonneg
    b2ClusterSeq_bijective hΦnn hΦnc hΦsym hfnn
    (b2_prefix_eval2Laurent_isReductiveLaurent hfnn hfnc)

/-- **Theorem 4.5 Step 2 (`G₂`)**: symmetric non-constant non-negative `G₂`-invariants are
reductive. -/
theorem isReductiveLaurent_g2 {Φ : MvPolynomial (Fin 8) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c) :
    IsReductiveLaurent (finiteTypeInvariantLaurent g2LaurentClusters Φ F) :=
  isReductiveLaurent_of_prefixes g2LaurentClusters g2ClusterSeq g2LaurentClusters_isNonneg
    g2ClusterSeq_bijective hΦnn hΦnc hΦsym hfnn
    (g2_prefix_eval2Laurent_isReductiveLaurent hfnn hfnc)

end StepTwoIrreducible

/-! ### 3. Two-Variable Dependence and Theorem 4.5 for `A₂`, `B₂`, `G₂` -/

section TheoremFourFiveIrreducible

private def HasEvalAt (v : Fin 2 → ℚ) (z : RatFun 2) (q : ℚ) : Prop :=
  ∃ P Q : MvPolynomial (Fin 2) ℚ, MvPolynomial.eval v Q ≠ 0 ∧
    z = algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) P /
      algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) Q ∧
    MvPolynomial.eval v P / MvPolynomial.eval v Q = q

private lemma algMap_ne_zero {v : Fin 2 → ℚ} {Q : MvPolynomial (Fin 2) ℚ}
    (hQ : MvPolynomial.eval v Q ≠ 0) : algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) Q ≠ 0 :=
  fun h0 ↦ hQ (by rw [(IsFractionRing.to_map_eq_zero_iff).mp h0, map_zero])

private lemma HasEvalAt.unique {v : Fin 2 → ℚ} {z : RatFun 2} {q₁ q₂ : ℚ}
    (h₁ : HasEvalAt v z q₁) (h₂ : HasEvalAt v z q₂) : q₁ = q₂ := by
  obtain ⟨P₁, Q₁, hQ₁, hz₁, rfl⟩ := h₁; obtain ⟨P₂, Q₂, hQ₂, hz₂, rfl⟩ := h₂
  have hrat := (div_eq_div_iff (algMap_ne_zero hQ₁) (algMap_ne_zero hQ₂)).mp (hz₁.symm.trans hz₂)
  rw [← map_mul, ← map_mul] at hrat
  have hev := congrArg (MvPolynomial.eval v) (IsFractionRing.injective _ _ hrat)
  simp only [map_mul] at hev; exact (div_eq_div_iff hQ₁ hQ₂).mpr hev

private lemma hasEvalAt_C (v : Fin 2 → ℚ) (c : ℚ) : HasEvalAt v (algebraMap ℚ (RatFun 2) c) c :=
  ⟨MvPolynomial.C c, 1, by simp,
    by rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply],
    by simp⟩

private lemma hasEvalAt_ratVar (v : Fin 2 → ℚ) (i : Fin 2) : HasEvalAt v (ratVar i) (v i) :=
  ⟨MvPolynomial.X i, 1, by simp, by simp [ratVar_def], by simp⟩

private lemma hasEvalAt_add {v : Fin 2 → ℚ} {z₁ z₂ : RatFun 2} {q₁ q₂ : ℚ}
    (h₁ : HasEvalAt v z₁ q₁) (h₂ : HasEvalAt v z₂ q₂) : HasEvalAt v (z₁ + z₂) (q₁ + q₂) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl, rfl⟩ := h₁; obtain ⟨P₂, Q₂, hQ₂, rfl, rfl⟩ := h₂
  have := algMap_ne_zero hQ₁; have := algMap_ne_zero hQ₂
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by simp [hQ₁, hQ₂], ?_, ?_⟩ <;>
    · simp only [map_add, map_mul]; field_simp

private lemma hasEvalAt_mul {v : Fin 2 → ℚ} {z₁ z₂ : RatFun 2} {q₁ q₂ : ℚ}
    (h₁ : HasEvalAt v z₁ q₁) (h₂ : HasEvalAt v z₂ q₂) : HasEvalAt v (z₁ * z₂) (q₁ * q₂) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl, rfl⟩ := h₁; obtain ⟨P₂, Q₂, hQ₂, rfl, rfl⟩ := h₂
  exact ⟨P₁ * P₂, Q₁ * Q₂, by simp [hQ₁, hQ₂], by simp only [map_mul]; ring,
    by simp only [map_mul]; ring⟩

private lemma hasEvalAt_div {v : Fin 2 → ℚ} {z₁ z₂ : RatFun 2} {q₁ q₂ : ℚ}
    (h₁ : HasEvalAt v z₁ q₁) (h₂ : HasEvalAt v z₂ q₂) (hq₂ : q₂ ≠ 0) :
    HasEvalAt v (z₁ / z₂) (q₁ / q₂) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl, rfl⟩ := h₁; obtain ⟨P₂, Q₂, hQ₂, rfl, hev₂⟩ := h₂
  have hP₂ : MvPolynomial.eval v P₂ ≠ 0 := fun h0 ↦ hq₂ (by rw [← hev₂, h0, zero_div])
  have := algMap_ne_zero hQ₁; have := algMap_ne_zero hQ₂; have := algMap_ne_zero hP₂
  refine ⟨P₁ * Q₂, Q₁ * P₂, by simp [hQ₁, hP₂], ?_, ?_⟩ <;>
    · simp only [map_mul, ← hev₂]; field_simp

private lemma hasEvalAt_zpow {v : Fin 2 → ℚ} {z : RatFun 2} {q : ℚ}
    (h : HasEvalAt v z q) (hq : q ≠ 0) : ∀ k : ℤ, HasEvalAt v (z ^ k) (q ^ k)
  | Int.ofNat n => by
    obtain ⟨P, Q, hQ, rfl, rfl⟩ := h
    exact ⟨P ^ n, Q ^ n, by simp [hQ], by simp [div_pow], by simp [div_pow]⟩
  | Int.negSucc n => by
    obtain ⟨P, Q, hQ, rfl, hev⟩ := h
    have hP : MvPolynomial.eval v P ≠ 0 := fun h0 ↦ hq (by rw [← hev, h0, zero_div])
    rw [zpow_negSucc, zpow_negSucc, div_pow, ← hev, div_pow, inv_div, inv_div]
    exact ⟨Q ^ (n + 1), P ^ (n + 1), by simp [hP], by simp, by simp⟩

private lemma hasEvalAt_sum {ι : Type*} (v : Fin 2 → ℚ) (s : Finset ι)
    (z : ι → RatFun 2) (q : ι → ℚ) (h : ∀ i ∈ s, HasEvalAt v (z i) (q i)) :
    HasEvalAt v (∑ i ∈ s, z i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasEvalAt_C v 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasEvalAt_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma hasEvalAt_map_laurentToRatFun (φ : RatFun 2 →ₐ[ℚ] RatFun 2)
    {a b w₀ w₁ : ℚ} (hw₀ : w₀ ≠ 0) (hw₁ : w₁ ≠ 0)
    (h0 : HasEvalAt (fun i : Fin 2 ↦ if i = 0 then a else b) (φ (ratVar 0)) w₀)
    (h1 : HasEvalAt (fun i : Fin 2 ↦ if i = 0 then a else b) (φ (ratVar 1)) w₁)
    (L : LaurentPoly2) :
    HasEvalAt (fun i : Fin 2 ↦ if i = 0 then a else b)
      (φ (laurentToRatFun L)) (laurentEval w₀ w₁ hw₀ hw₁ L) := by
  rw [laurentToRatFun_apply, laurentEval_apply_eq_sum]
  change HasEvalAt _ (φ (∑ p ∈ L.coeff.support,
    algebraMap ℚ (RatFun 2) (L.coeff p) * (ratVar 0 ^ p.1 * ratVar 1 ^ p.2))) _
  rw [map_sum]; refine hasEvalAt_sum _ _ _ _ fun p _ ↦ ?_
  rw [map_mul, AlgHom.commutes, map_mul, map_zpow₀, map_zpow₀]
  exact hasEvalAt_mul (hasEvalAt_C _ _)
    (hasEvalAt_mul (hasEvalAt_zpow h0 hw₀ p.1) (hasEvalAt_zpow h1 hw₁ p.2))

private lemma laurentEval_eq_of_seedEval_zero_one {m n : ℕ} {L : LaurentPoly2}
    (hinv0 : seedEval (rankTwoMatrix_allDiagZero (Int.natCast_nonneg m) (Int.natCast_nonneg n))
      [0] (laurentToRatFun L) = laurentToRatFun L)
    (hinv1 : seedEval (rankTwoMatrix_allDiagZero (Int.natCast_nonneg m) (Int.natCast_nonneg n))
      [1] (laurentToRatFun L) = laurentToRatFun L) {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ h0 : (b ^ n + 1) / a ≠ 0,
      laurentEval ((b ^ n + 1) / a) b h0 hb L = laurentEval a b ha hb L) ∧
    (∀ h1 : (a ^ m + 1) / b ≠ 0,
      laurentEval a ((a ^ m + 1) / b) ha h1 L = laurentEval a b ha hb L) := by
  have hall := rankTwoMatrix_allDiagZero (Int.natCast_nonneg m) (Int.natCast_nonneg n)
  let v : Fin 2 → ℚ := fun i ↦ if i = 0 then a else b
  have h1 : HasEvalAt v 1 1 := by simpa using hasEvalAt_C v 1
  have hv0 : HasEvalAt v (ratVar 0) a := hasEvalAt_ratVar v 0
  have hv1 : HasEvalAt v (ratVar 1) b := hasEvalAt_ratVar v 1
  have hbase := hasEvalAt_map_laurentToRatFun (AlgHom.id ℚ (RatFun 2)) ha hb hv0 hv1 L
  constructor
  · intro h0
    have hs0 : seedEval hall [0] (ratVar 0) = (ratVar 1 ^ n + 1) / ratVar 0 := by
      rw [seedEval_ratVar]; simp [TauCeti.ClusterSeed.mutate_x_same,
        TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
        TauCeti.clusterNegMonomial_def, Fin.prod_univ_two, div_eq_mul_inv]; ring
    have hs1 : seedEval hall [0] (ratVar 1) = ratVar 1 := by
      rw [seedEval_ratVar, TauCeti.ClusterSeed.mutateWord_singleton,
        TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide : (1 : Fin 2) ≠ 0), initialSeed_x]
    have ev0 : HasEvalAt v ((seedEval hall [0]).toAlgHom (ratVar 0)) ((b ^ n + 1) / a) := by
      rw [AlgEquiv.coe_toAlgHom, hs0]
      exact hasEvalAt_div (hasEvalAt_add (by simpa using hasEvalAt_zpow hv1 hb n) h1) hv0 ha
    have ev1 : HasEvalAt v ((seedEval hall [0]).toAlgHom (ratVar 1)) b := by
      rw [AlgEquiv.coe_toAlgHom, hs1]; exact hv1
    have hL1 := hasEvalAt_map_laurentToRatFun (seedEval hall [0]).toAlgHom h0 hb ev0 ev1 L
    change HasEvalAt v (seedEval hall [0] (laurentToRatFun L)) _ at hL1
    rw [hinv0] at hL1; exact hL1.unique hbase
  · intro h1'
    have hs0 : seedEval hall [1] (ratVar 0) = ratVar 0 := by
      rw [seedEval_ratVar, TauCeti.ClusterSeed.mutateWord_singleton,
        TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide : (0 : Fin 2) ≠ 1), initialSeed_x]
    have hs1 : seedEval hall [1] (ratVar 1) = (ratVar 0 ^ m + 1) / ratVar 1 := by
      rw [seedEval_ratVar]; simp [TauCeti.ClusterSeed.mutate_x_same,
        TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
        TauCeti.clusterNegMonomial_def, Fin.prod_univ_two, div_eq_mul_inv]; ring
    have ev0 : HasEvalAt v ((seedEval hall [1]).toAlgHom (ratVar 0)) a := by
      rw [AlgEquiv.coe_toAlgHom, hs0]; exact hv0
    have ev1 : HasEvalAt v ((seedEval hall [1]).toAlgHom (ratVar 1)) ((a ^ m + 1) / b) := by
      rw [AlgEquiv.coe_toAlgHom, hs1]
      exact hasEvalAt_div (hasEvalAt_add (by simpa using hasEvalAt_zpow hv0 ha m) h1) hv1 hb
    have hL1 := hasEvalAt_map_laurentToRatFun (seedEval hall [1]).toAlgHom ha h1' ev0 ev1 L
    change HasEvalAt v (seedEval hall [1] (laurentToRatFun L)) _ at hL1
    rw [hinv1] at hL1; exact hL1.unique hbase

/-- Single-step `seedEval` mutation invariance of `laurentToRatFun` applied to
`finiteTypeInvariantLaurent`, matching Section 4 of Chen--Li (`arXiv:2501.09435`). -/
theorem seedEval_finiteTypeInvariantLaurent_eq {c : ℕ} [NeZero c]
    {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (laurentTable : Fin c → LaurentPoly2 × LaurentPoly2) (ratTable : Fin c → RatFun 2 × RatFun 2)
    (hmatch : ∀ i : Fin c,
      (laurentToRatFun (laurentTable i).1, laurentToRatFun (laurentTable i).2) = ratTable i)
    (hmain : ∀ i : Fin c,
      (((initialSeed (rankTwoMatrix m n)).mutateWord (altWord i.val)).x 0,
       ((initialSeed (rankTwoMatrix m n)).mutateWord (altWord i.val)).x 1) = ratTable i)
    (hperm0 : ∀ i : Fin c,
      (seedEval (rankTwoMatrix_allDiagZero hm hn) [0] (ratTable i).1,
       seedEval (rankTwoMatrix_allDiagZero hm hn) [0] (ratTable i).2) = ratTable (1 - i))
    (hperm1 : ∀ i : Fin c,
      (seedEval (rankTwoMatrix_allDiagZero hm hn) [1] (ratTable i).1,
       seedEval (rankTwoMatrix_allDiagZero hm hn) [1] (ratTable i).2) = ratTable (-1 - i))
    (Φ : MvPolynomial (Fin c) ℚ) (hΦsym : MvPolynomial.IsSymmetric Φ)
    (F : MvPolynomial (Fin 2) ℚ) (d : Fin 2) :
    seedEval (rankTwoMatrix_allDiagZero hm hn) [d]
        (laurentToRatFun (finiteTypeInvariantLaurent laurentTable Φ F)) =
      laurentToRatFun (finiteTypeInvariantLaurent laurentTable Φ F) := by
  have hall := rankTwoMatrix_allDiagZero hm hn
  rw [laurentToRatFun_finiteTypeInvariantLaurent_seedEval hall laurentTable (fun i ↦ by
    rw [hmatch i, seedEval_ratVar, seedEval_ratVar, hmain i]) Φ F]
  let Frat : RatFun 2 := algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) F
  let σ : Equiv.Perm (Fin c) :=
    if d = 0 then Equiv.subLeft (1 : Fin c) else Equiv.subLeft (-1 : Fin c)
  have hσ : ∀ i : Fin c,
      (seedEval hall [d] (ratTable i).1, seedEval hall [d] (ratTable i).2) = ratTable (σ i) := by
    fin_cases d <;> [exact hperm0; exact hperm1]
  have hstep : ∀ i : Fin c, seedEval hall [d] (seedEval hall (altWord i.val) Frat) =
      seedEval hall (altWord (σ i).val) Frat := fun i ↦ DFunLike.congr_fun (by
    apply ratFun_algEquiv_ext; intro j; rw [AlgEquiv.trans_apply, seedEval_ratVar, seedEval_ratVar]
    have hi := hmain i; have hσi := hmain (σ i); have hs := hσ i
    fin_cases j <;> dsimp only
    · exact (congrArg (seedEval hall [d]) (congrArg Prod.fst hi)).trans
        ((congrArg Prod.fst hs).trans (congrArg Prod.fst hσi).symm)
    · exact (congrArg (seedEval hall [d]) (congrArg Prod.snd hi)).trans
        ((congrArg Prod.snd hs).trans (congrArg Prod.snd hσi).symm) :
    (seedEval hall (altWord i.val)).trans (seedEval hall [d]) =
      seedEval hall (altWord (σ i).val)) Frat
  change (seedEval hall [d]).toAlgHom (MvPolynomial.aeval
    (fun i : Fin c ↦ seedEval hall (altWord i.val) Frat) Φ) = _
  rw [algHom_aeval, show (seedEval hall [d]).toAlgHom ∘
      (fun i : Fin c ↦ seedEval hall (altWord i.val) Frat) =
    (fun i : Fin c ↦ seedEval hall (altWord i.val) Frat) ∘ σ from funext hstep,
    ← MvPolynomial.aeval_rename, hΦsym σ]

/-- Every reductive bivariate Laurent polynomial maps to a non-constant rational function. -/
theorem not_isConstRatFun_of_isReductiveLaurent {L : LaurentPoly2} (hred : IsReductiveLaurent L) :
    ¬ IsConstRatFun (laurentToRatFun L) :=
  not_isConstRatFun_laurentToRatFun_of_ne fun c hc ↦ by
    obtain ⟨_, p, hp, _, _, hpne⟩ := (isReductiveLaurent_iff _).mp hred
    rw [hc, Finsupp.mem_support_iff, coeff_algebraMap] at hp
    split_ifs at hp with h0 <;> [exact hpne h0.symm; exact hp rfl]

private lemma isLaurentMutationInvariant_of_table {c : ℕ} [NeZero c]
    {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (laurentTable : Fin c → LaurentPoly2 × LaurentPoly2) (ratTable : Fin c → RatFun 2 × RatFun 2)
    (hmatch : ∀ i : Fin c,
      (laurentToRatFun (laurentTable i).1, laurentToRatFun (laurentTable i).2) = ratTable i)
    (hmain : ∀ i : Fin c,
      (((initialSeed (rankTwoMatrix m n)).mutateWord (altWord i.val)).x 0,
       ((initialSeed (rankTwoMatrix m n)).mutateWord (altWord i.val)).x 1) = ratTable i)
    (hperm0 : ∀ i : Fin c,
      (seedEval (rankTwoMatrix_allDiagZero hm hn) [0] (ratTable i).1,
       seedEval (rankTwoMatrix_allDiagZero hm hn) [0] (ratTable i).2) = ratTable (1 - i))
    (hperm1 : ∀ i : Fin c,
      (seedEval (rankTwoMatrix_allDiagZero hm hn) [1] (ratTable i).1,
       seedEval (rankTwoMatrix_allDiagZero hm hn) [1] (ratTable i).2) = ratTable (-1 - i))
    (Φ : MvPolynomial (Fin c) ℚ) (hΦsym : MvPolynomial.IsSymmetric Φ)
    (F : MvPolynomial (Fin 2) ℚ)
    (hnc : ¬ IsConstRatFun (laurentToRatFun (finiteTypeInvariantLaurent laurentTable Φ F))) :
    IsLaurentMutationInvariant (rankTwoMatrix m n)
      (laurentToRatFun (finiteTypeInvariantLaurent laurentTable Φ F)) := by
  have hall := rankTwoMatrix_allDiagZero hm hn
  refine ⟨(isMutationInvariant_iff_oneStep_of_subset_sign hall (fun w ↦ by
    rw [mutateWord_rankTwo_B m n hm hn]; split_ifs <;> simp) _).mpr ⟨hnc, fun d ↦ ?_⟩,
    laurentToRatFun_mem_seedLaurentSubalgebra _ _⟩
  exact seedEval_finiteTypeInvariantLaurent_eq hm hn laurentTable ratTable hmatch hmain hperm0
    hperm1 Φ hΦsym F d

/-- **Section 4 (`A₂` Laurent mutation invariance)**: for symmetric non-constant non-negative `Φ`
and non-constant non-negative `F`, the `A₂`-invariant embeds into `RatFun 2` as a non-constant
Laurent mutation invariant of `rankTwoMatrix 1 1`. -/
theorem isLaurentMutationInvariant_a2 {Φ : MvPolynomial (Fin 10) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c) :
    IsLaurentMutationInvariant (rankTwoMatrix 1 1)
      (laurentToRatFun (finiteTypeInvariantLaurent a2LaurentClusters Φ F)) :=
  isLaurentMutationInvariant_of_table zero_le_one zero_le_one a2LaurentClusters a2Clusters
    laurentToRatFun_a2LaurentClusters a2Clusters_properties.1 a2Clusters_properties.2.2.1
    a2Clusters_properties.2.2.2.1 Φ hΦsym F
    (not_isConstRatFun_of_isReductiveLaurent (isReductiveLaurent_a2 hΦnn hΦnc hΦsym hfnn hfnc))

/-- **Section 4 (`B₂` Laurent mutation invariance)**: for symmetric non-constant non-negative `Φ`
and non-constant non-negative `F`, the `B₂`-invariant embeds into `RatFun 2` as a non-constant
Laurent mutation invariant of `rankTwoMatrix 1 2`. -/
theorem isLaurentMutationInvariant_b2 {Φ : MvPolynomial (Fin 6) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c) :
    IsLaurentMutationInvariant (rankTwoMatrix 1 2)
      (laurentToRatFun (finiteTypeInvariantLaurent b2LaurentClusters Φ F)) :=
  isLaurentMutationInvariant_of_table zero_le_one (by decide) b2LaurentClusters b2Clusters
    laurentToRatFun_b2LaurentClusters b2Clusters_properties.1 b2Clusters_properties.2.2.1
    b2Clusters_properties.2.2.2.1 Φ hΦsym F
    (not_isConstRatFun_of_isReductiveLaurent (isReductiveLaurent_b2 hΦnn hΦnc hΦsym hfnn hfnc))

/-- **Section 4 (`G₂` Laurent mutation invariance)**: for symmetric non-constant non-negative `Φ`
and non-constant non-negative `F`, the `G₂`-invariant embeds into `RatFun 2` as a non-constant
Laurent mutation invariant of `rankTwoMatrix 1 3`. -/
theorem isLaurentMutationInvariant_g2 {Φ : MvPolynomial (Fin 8) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c) :
    IsLaurentMutationInvariant (rankTwoMatrix 1 3)
      (laurentToRatFun (finiteTypeInvariantLaurent g2LaurentClusters Φ F)) :=
  isLaurentMutationInvariant_of_table zero_le_one (by decide) g2LaurentClusters g2Clusters
    laurentToRatFun_g2LaurentClusters g2Clusters_properties.1 g2Clusters_properties.2.2.1
    g2Clusters_properties.2.2.2.1 Φ hΦsym F
    (not_isConstRatFun_of_isReductiveLaurent (isReductiveLaurent_g2 hΦnn hΦnc hΦsym hfnn hfnc))

private lemma laurentEval_eq_of_eq {a₁ a₂ b₁ b₂ : ℚ} {ha₁ : a₁ ≠ 0} {ha₂ : a₂ ≠ 0}
    {hb₁ : b₁ ≠ 0} {hb₂ : b₂ ≠ 0} (h1 : a₁ = a₂) (h2 : b₁ = b₂) (L : LaurentPoly2) :
    laurentEval a₁ b₁ ha₁ hb₁ L = laurentEval a₂ b₂ ha₂ hb₂ L := by subst h1; subst h2; rfl

private lemma laurentEval_eq_of_not_dependsOnY {L : LaurentPoly2} (hy : ¬ DependsOnY L)
    {a b₁ b₂ : ℚ} (ha : a ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    laurentEval a b₁ ha hb₁ L = laurentEval a b₂ ha hb₂ L := by
  rw [laurentEval_apply_eq_sum, laurentEval_apply_eq_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp2 : p.2 = 0 := by_contra fun hne ↦ hy ((dependsOnY_iff _).mpr ⟨p, hp, hne⟩)
  simp [hp2]

private lemma laurentEval_eq_of_not_dependsOnX {L : LaurentPoly2} (hx : ¬ DependsOnX L)
    {a₁ a₂ b : ℚ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb : b ≠ 0) :
    laurentEval a₁ b ha₁ hb L = laurentEval a₂ b ha₂ hb L := by
  rw [laurentEval_apply_eq_sum, laurentEval_apply_eq_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 : p.1 = 0 := by_contra fun hne ↦ hx ((dependsOnX_iff _).mpr ⟨p, hp, hne⟩)
  simp [hp1]

private theorem dependsOnX_and_dependsOnY_of_rankTwo_invariant {c : ℕ} [NeZero c]
    (nB : ℕ) (hnB : 0 < nB) (laurentTable : Fin c → LaurentPoly2 × LaurentPoly2)
    (ratTable : Fin c → RatFun 2 × RatFun 2)
    (hmatch : ∀ i : Fin c,
      (laurentToRatFun (laurentTable i).1, laurentToRatFun (laurentTable i).2) = ratTable i)
    (hmain : ∀ i : Fin c,
      (((initialSeed (rankTwoMatrix 1 nB)).mutateWord (altWord i.val)).x 0,
       ((initialSeed (rankTwoMatrix 1 nB)).mutateWord (altWord i.val)).x 1) = ratTable i)
    (hperm0 : ∀ i : Fin c,
      (seedEval (rankTwoMatrix_allDiagZero zero_le_one (Int.natCast_nonneg nB))
        [0] (ratTable i).1,
       seedEval (rankTwoMatrix_allDiagZero zero_le_one (Int.natCast_nonneg nB))
        [0] (ratTable i).2) = ratTable (1 - i))
    (hperm1 : ∀ i : Fin c,
      (seedEval (rankTwoMatrix_allDiagZero zero_le_one (Int.natCast_nonneg nB))
        [1] (ratTable i).1,
       seedEval (rankTwoMatrix_allDiagZero zero_le_one (Int.natCast_nonneg nB))
        [1] (ratTable i).2) = ratTable (-1 - i))
    {Φ : MvPolynomial (Fin c) ℚ} (hΦsym : MvPolynomial.IsSymmetric Φ)
    (F : MvPolynomial (Fin 2) ℚ)
    (hred : IsReductiveLaurent (finiteTypeInvariantLaurent laurentTable Φ F)) :
    DependsOnX (finiteTypeInvariantLaurent laurentTable Φ F) ∧
      DependsOnY (finiteTypeInvariantLaurent laurentTable Φ F) := by
  let T := finiteTypeInvariantLaurent laurentTable Φ F
  have hinv0 := seedEval_finiteTypeInvariantLaurent_eq zero_le_one (Int.natCast_nonneg nB)
    laurentTable ratTable hmatch hmain hperm0 hperm1 Φ hΦsym F 0
  have hinv1 := seedEval_finiteTypeInvariantLaurent_eq zero_le_one (Int.natCast_nonneg nB)
    laurentTable ratTable hmatch hmain hperm0 hperm1 Φ hΦsym F 1
  let C : ℚ := laurentEval 1 1 one_ne_zero one_ne_zero T
  have hx : DependsOnX T := by
    by_contra hnx
    have hy := hred.hasPosXTerm_or_hasPosYTerm.elim (fun h ↦ (hnx h.dependsOnX).elim) (·.dependsOnY)
    have hinf : ({y : ℕ | ∃ hy₀ : 0 < y,
        laurentEval 1 (y : ℚ) one_ne_zero (Nat.cast_ne_zero.mpr hy₀.ne') T = C}).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 2)
        (fun _ _ h ↦ by dsimp only at h; omega) fun k ↦ ⟨by omega, by
          have hk1 : (0 : ℚ) < (k + 1 : ℕ) := by positivity
          have heq2 : (((k + 1 : ℕ) : ℚ) ^ 1 + 1) / 1 = ((k + 2 : ℕ) : ℚ) := by push_cast; ring
          calc laurentEval 1 ((k + 2 : ℕ) : ℚ) one_ne_zero _ T
              = laurentEval ((k + 1 : ℕ) : ℚ) ((((k + 1 : ℕ) : ℚ) ^ 1 + 1) / 1)
                  hk1.ne' (by rw [heq2]; positivity) T :=
                (laurentEval_eq_of_not_dependsOnX hnx _ hk1.ne' _).trans
                  (laurentEval_eq_of_eq rfl heq2.symm T)
            _ = laurentEval ((k + 1 : ℕ) : ℚ) 1 hk1.ne' one_ne_zero T :=
                (laurentEval_eq_of_seedEval_zero_one hinv0 hinv1 hk1.ne' one_ne_zero).2 _
            _ = C := laurentEval_eq_of_not_dependsOnX hnx hk1.ne' one_ne_zero one_ne_zero⟩
    exact hinf (finite_pos_y_of_dependsOnY hred.isNonnegLaurent hy zero_lt_one C)
  have hy : DependsOnY T := by
    by_contra hny
    have hinf : ({y : ℕ | ∃ hy₀ : 0 < y, laurentEval 1 (y : ℚ) one_ne_zero
        (Nat.cast_ne_zero.mpr hy₀.ne') (swapVars T) = C}).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (k + 1) ^ nB + 1)
        (fun a b hab ↦ by
          dsimp only at hab
          have := Nat.pow_left_injective hnB.ne' (by omega : (a + 1) ^ nB = (b + 1) ^ nB); omega)
        fun k ↦ ⟨by positivity, by
          have hk1 : (0 : ℚ) < (k + 1 : ℕ) := by positivity
          have heq2 : ((((k + 1 : ℕ) : ℚ) ^ nB + 1) / 1) =
              (((k + 1) ^ nB + 1 : ℕ) : ℚ) := by push_cast; ring
          rw [laurentEval_swapVars]
          calc laurentEval (((k + 1) ^ nB + 1 : ℕ) : ℚ) 1 _ one_ne_zero T
              = laurentEval ((((k + 1 : ℕ) : ℚ) ^ nB + 1) / 1) ((k + 1 : ℕ) : ℚ)
                  (by rw [heq2]; positivity) hk1.ne' T :=
                (laurentEval_eq_of_not_dependsOnY hny _ one_ne_zero hk1.ne').trans
                  (laurentEval_eq_of_eq heq2.symm rfl T)
            _ = laurentEval 1 ((k + 1 : ℕ) : ℚ) one_ne_zero hk1.ne' T :=
                (laurentEval_eq_of_seedEval_zero_one hinv0 hinv1 one_ne_zero hk1.ne').1 _
            _ = C := laurentEval_eq_of_not_dependsOnY hny one_ne_zero hk1.ne' one_ne_zero⟩
    exact hinf (finite_pos_y_of_dependsOnY (IsNonnegLaurent.swapVars_iff.mpr hred.isNonnegLaurent)
      (dependsOnX_iff_swapVars.mp hx) zero_lt_one C)
  exact ⟨hx, hy⟩

/-- Every reductive `A₂`-invariant depends genuinely on both `x₁` and `x₂`. -/
theorem dependsOnX_and_dependsOnY_of_a2_invariant {Φ : MvPolynomial (Fin 10) ℚ}
    (hΦsym : MvPolynomial.IsSymmetric Φ) (F : MvPolynomial (Fin 2) ℚ)
    (hred : IsReductiveLaurent (finiteTypeInvariantLaurent a2LaurentClusters Φ F)) :
    DependsOnX (finiteTypeInvariantLaurent a2LaurentClusters Φ F) ∧
      DependsOnY (finiteTypeInvariantLaurent a2LaurentClusters Φ F) :=
  dependsOnX_and_dependsOnY_of_rankTwo_invariant 1 one_pos a2LaurentClusters a2Clusters
    laurentToRatFun_a2LaurentClusters a2Clusters_properties.1 a2Clusters_properties.2.2.1
    a2Clusters_properties.2.2.2.1 hΦsym F hred

/-- Every reductive `B₂`-invariant depends genuinely on both `x₁` and `x₂`. -/
theorem dependsOnX_and_dependsOnY_of_b2_invariant {Φ : MvPolynomial (Fin 6) ℚ}
    (hΦsym : MvPolynomial.IsSymmetric Φ) (F : MvPolynomial (Fin 2) ℚ)
    (hred : IsReductiveLaurent (finiteTypeInvariantLaurent b2LaurentClusters Φ F)) :
    DependsOnX (finiteTypeInvariantLaurent b2LaurentClusters Φ F) ∧
      DependsOnY (finiteTypeInvariantLaurent b2LaurentClusters Φ F) :=
  dependsOnX_and_dependsOnY_of_rankTwo_invariant 2 (by decide) b2LaurentClusters b2Clusters
    laurentToRatFun_b2LaurentClusters b2Clusters_properties.1 b2Clusters_properties.2.2.1
    b2Clusters_properties.2.2.2.1 hΦsym F hred

/-- Every reductive `G₂`-invariant depends genuinely on both `x₁` and `x₂`. -/
theorem dependsOnX_and_dependsOnY_of_g2_invariant {Φ : MvPolynomial (Fin 8) ℚ}
    (hΦsym : MvPolynomial.IsSymmetric Φ) (F : MvPolynomial (Fin 2) ℚ)
    (hred : IsReductiveLaurent (finiteTypeInvariantLaurent g2LaurentClusters Φ F)) :
    DependsOnX (finiteTypeInvariantLaurent g2LaurentClusters Φ F) ∧
      DependsOnY (finiteTypeInvariantLaurent g2LaurentClusters Φ F) :=
  dependsOnX_and_dependsOnY_of_rankTwo_invariant 3 (by decide) g2LaurentClusters g2Clusters
    laurentToRatFun_g2LaurentClusters g2Clusters_properties.1 g2Clusters_properties.2.2.1
    g2Clusters_properties.2.2.2.1 hΦsym F hred

/-- **Theorem 4.5 / Theorem 1.2 (`A₂`)**: `T(x₁, x₂) = C` has finitely many positive integer
solutions for symmetric non-constant non-negative `Φ` and non-constant non-negative `F`. -/
theorem finite_pos_solutions_a2 {Φ : MvPolynomial (Fin 10) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c) (C : ℚ) :
    {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
      laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne')
        (finiteTypeInvariantLaurent a2LaurentClusters Φ F) = C}.Finite :=
  let hred := isReductiveLaurent_a2 hΦnn hΦnc hΦsym hfnn hfnc
  let ⟨hx, hy⟩ := dependsOnX_and_dependsOnY_of_a2_invariant hΦsym F hred
  finite_pos_solutions_of_isReductiveLaurent hred hx hy C

/-- **Theorem 4.5 / Theorem 1.2 (`B₂`)**: `T(x₁, x₂) = C` has finitely many positive integer
solutions for symmetric non-constant non-negative `Φ` and non-constant non-negative `F`. -/
theorem finite_pos_solutions_b2 {Φ : MvPolynomial (Fin 6) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c) (C : ℚ) :
    {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
      laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne')
        (finiteTypeInvariantLaurent b2LaurentClusters Φ F) = C}.Finite :=
  let hred := isReductiveLaurent_b2 hΦnn hΦnc hΦsym hfnn hfnc
  let ⟨hx, hy⟩ := dependsOnX_and_dependsOnY_of_b2_invariant hΦsym F hred
  finite_pos_solutions_of_isReductiveLaurent hred hx hy C

/-- **Theorem 4.5 / Theorem 1.2 (`G₂`)**: `T(x₁, x₂) = C` has finitely many positive integer
solutions for symmetric non-constant non-negative `Φ` and non-constant non-negative `F`. -/
theorem finite_pos_solutions_g2 {Φ : MvPolynomial (Fin 8) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c) (C : ℚ) :
    {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
      laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne')
        (finiteTypeInvariantLaurent g2LaurentClusters Φ F) = C}.Finite :=
  let hred := isReductiveLaurent_g2 hΦnn hΦnc hΦsym hfnn hfnc
  let ⟨hx, hy⟩ := dependsOnX_and_dependsOnY_of_g2_invariant hΦsym F hred
  finite_pos_solutions_of_isReductiveLaurent hred hx hy C

end TheoremFourFiveIrreducible

/-! ### 4. Sharp `A₁ × A₁` Classification -/

section SharpA1A1

private lemma a1a1_prefix_support_and_reductive {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ u, 0 ≤ F.coeff u) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c) :
    let Q := fun j : Fin 4 ↦ eval2Laurent F (a1a1LaurentClusters (a1a1ClusterSeq j))
    IsReductiveLaurent (Q 0) ∧ (∃ p ∈ (Q 0 * Q 1).coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
      IsReductiveLaurent (Q 0 * Q 1 * Q 2) ∧ 0 < (Q 0 * Q 1 * Q 2 * Q 3).coeff (0, 0) := by
  obtain ⟨u, hu, hune⟩ := exists_nonzero_coeff F hfnc
  have hc : 0 < F.coeff u := lt_of_le_of_ne (hfnn u) (MvPolynomial.mem_support_iff.mp hu).symm
  obtain ⟨_, hF'nn⟩ := mvPoly_split_monomial hfnn u
  let Cseq : Fin 4 → LaurentPoly2 × LaurentPoly2 := fun j ↦ a1a1LaurentClusters (a1a1ClusterSeq j)
  let P : Fin 4 → LaurentPoly2 := fun j ↦ F.coeff u • ((Cseq j).1 ^ u 0 * (Cseq j).2 ^ u 1)
  let Q : Fin 4 → LaurentPoly2 := fun j ↦ eval2Laurent F (Cseq j)
  have hP_eval (j : Fin 4) : P j = eval2Laurent (MvPolynomial.monomial u (F.coeff u)) (Cseq j) := by
    have h0 : (if (0 : Fin 2) = 0 then (Cseq j).1 else (Cseq j).2) = (Cseq j).1 := rfl
    have h1 : (if (1 : Fin 2) = 0 then (Cseq j).1 else (Cseq j).2) = (Cseq j).2 := rfl
    rw [eval2Laurent_apply, MvPolynomial.aeval_monomial,
      Finsupp.prod_of_support_subset u (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_two, h0, h1, ← Algebra.smul_def]
  have hP_nn (j : Fin 4) : IsNonnegLaurent (P j) :=
    (((a1a1LaurentClusters_isNonneg _).1.pow _).mul
      ((a1a1LaurentClusters_isNonneg _).2.pow _)).smul hc.le
  have hQP_diff (j : Fin 4) : IsNonnegLaurent (Q j - P j) := by
    have hsub : Q j - P j = eval2Laurent (F - MvPolynomial.monomial u (F.coeff u)) (Cseq j) := by
      dsimp only [Q]
      rw [hP_eval j, eval2Laurent_apply, eval2Laurent_apply, eval2Laurent_apply, map_sub]
    rw [hsub]
    exact isNonnegLaurent_eval2Laurent hF'nn
      (a1a1LaurentClusters_isNonneg _).1 (a1a1LaurentClusters_isNonneg _).2
  have hpref (k : ℕ) (hk4 : k ≤ 4) :
      ∃ R, IsNonnegLaurent R ∧
        (∏ j : Fin k, Q (Fin.castLE hk4 j)) = (∏ j : Fin k, P (Fin.castLE hk4 j)) + R :=
    ⟨_, isNonnegLaurent_prod_sub_of_le Finset.univ (fun j ↦ P (Fin.castLE hk4 j))
      (fun j ↦ Q (Fin.castLE hk4 j)) (fun j _ ↦ hP_nn _) (fun j _ ↦ hQP_diff _), by ring⟩
  have hQ0 : Q 0 = mvPolyToLaurent F := by
    have h00 : Cseq 0 = (lx, ly) := by
      simp [Cseq, a1a1ClusterSeq_apply, a1a1LaurentClusters_apply, lx_def, ly_def]
    rw [show Q 0 = eval2Laurent F (Cseq 0) from rfl, h00, eval2Laurent_lx_ly]
  have h01 := hQ0 ▸ mvPolyToLaurent_isReductiveLaurent_of_nonconst hfnn hfnc
  obtain ⟨R2, hR2, hQ2⟩ := hpref 2 (by decide)
  have hP2 : (∏ j : Fin 2, P (Fin.castLE (by decide) j)) =
      (F.coeff u ^ 2 * 2 ^ u 0) • lmon 0 (2 * (u 1 : ℤ)) := by
    rw [Fin.prod_univ_two]
    have hfst : (Cseq 0).1 * (Cseq 1).1 = 2 := by
      simpa [Cseq, a1a1ClusterSeq_apply] using a1a1Cluster_pair01_eq_and_reductive.1
    have hsnd : (Cseq 0).2 * (Cseq 1).2 = ly ^ 2 := by
      simpa [Cseq, a1a1ClusterSeq_apply] using a1a1Cluster_pair01_eq_and_reductive.2.1
    change P 0 * P 1 = _; dsimp only [P]
    rw [show (F.coeff u • ((Cseq 0).1 ^ u 0 * (Cseq 0).2 ^ u 1)) *
        (F.coeff u • ((Cseq 1).1 ^ u 0 * (Cseq 1).2 ^ u 1)) = (F.coeff u * F.coeff u) •
          (((Cseq 0).1 * (Cseq 1).1) ^ u 0 * ((Cseq 0).2 * (Cseq 1).2) ^ u 1) by
      simp only [Algebra.smul_def, map_mul]; ring,
      hfst, hsnd, ly_def, lmon_pow, lmon_pow, ← map_ofNat (algebraMap ℚ LaurentPoly2) 2,
      ← (algebraMap ℚ LaurentPoly2).map_pow, ← Algebra.smul_def, smul_smul]
    congr 1
    · ring
    · congr 1; ring
  have h2_mem : (0, 2 * (u 1 : ℤ)) ∈ (Q 0 * Q 1).coeff.support := by
    rw [show Q 0 * Q 1 = ∏ j : Fin 2, Q (Fin.castLE (by decide) j) by rw [Fin.prod_univ_two]; rfl,
      hQ2]
    refine (isNonnegLaurent_prod _ _ fun j _ ↦ hP_nn _).mem_support_add_left hR2 ?_
    rw [hP2, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_lmon]
    simp [hc.ne']
  obtain ⟨R3, hR3, hQ3⟩ := hpref 3 (by decide)
  have hP3_red : IsReductiveLaurent (∏ j : Fin 3, P (Fin.castLE (by decide) j)) := by
    rw [show (∏ j : Fin 3, P (Fin.castLE (by decide) j)) =
        (F.coeff u ^ 3) • ((2 * lx) ^ u 0 * (2 * ly) ^ u 1) by
      simp only [P, Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Finset.prod_pow, map_pow]
      rw [a1a1Cluster_prefix3_eq_and_reductive.1, a1a1Cluster_prefix3_eq_and_reductive.2.1]]
    refine IsReductiveLaurent.smul (pow_pos hc 3) ?_
    have h01' : 0 < u 0 ∨ 0 < u 1 := by
      by_contra hnone; push Not at hnone; apply hune; ext i; fin_cases i <;> simp <;> omega
    have hr1 :=
      a1a1Cluster_prefix3_eq_and_reductive.1 ▸ a1a1Cluster_prefix3_eq_and_reductive.2.2.1
    have hr2 :=
      a1a1Cluster_prefix3_eq_and_reductive.2.1 ▸ a1a1Cluster_prefix3_eq_and_reductive.2.2.2
    rcases h01' with hs0 | hs1
    · by_cases hs1' : 0 < u 1 <;> [exact (hr1.pow _ hs0).mul (hr2.pow _ hs1');
        (rw [show u 1 = 0 by omega, pow_zero, mul_one]; exact hr1.pow _ hs0)]
    · by_cases hs0' : 0 < u 0 <;> [exact (hr1.pow _ hs0').mul (hr2.pow _ hs1);
        (rw [show u 0 = 0 by omega, pow_zero, one_mul]; exact hr2.pow _ hs1)]
  have h3_red : IsReductiveLaurent (Q 0 * Q 1 * Q 2) := by
    rw [show Q 0 * Q 1 * Q 2 = ∏ j : Fin 3, Q (Fin.castLE (by decide) j) by
      rw [Fin.prod_univ_three]; rfl, hQ3]
    exact hP3_red.add_nonneg hR3
  obtain ⟨R4, hR4, hQ4⟩ := hpref 4 le_rfl
  have hP4_fst : (∏ j : Fin 4, (Cseq j).1) = 4 := by
    rw [Fin.prod_univ_four]; simp only [Cseq, a1a1ClusterSeq_apply]
    calc (a1a1LaurentClusters 0).1 * (a1a1LaurentClusters 1).1 *
          (a1a1LaurentClusters 3).1 * (a1a1LaurentClusters 2).1
        = ∏ j : Fin 4, (a1a1LaurentClusters j).1 := by rw [Fin.prod_univ_four]; ring
      _ = 4 := a1a1Cluster_prod4_eq.1
  have hP4_snd : (∏ j : Fin 4, (Cseq j).2) = 4 := by
    rw [Fin.prod_univ_four]; simp only [Cseq, a1a1ClusterSeq_apply]
    calc (a1a1LaurentClusters 0).2 * (a1a1LaurentClusters 1).2 *
          (a1a1LaurentClusters 3).2 * (a1a1LaurentClusters 2).2
        = ∏ j : Fin 4, (a1a1LaurentClusters j).2 := by rw [Fin.prod_univ_four]; ring
      _ = 4 := a1a1Cluster_prod4_eq.2
  have hP4_prod : (∏ j : Fin 4, P (Fin.castLE le_rfl j)) =
      algebraMap ℚ LaurentPoly2 (F.coeff u ^ 4 * 4 ^ u 0 * 4 ^ u 1) := by
    simp only [P, Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow, Fin.castLE_rfl, id_eq]
    rw [hP4_fst, hP4_snd, ← map_ofNat (algebraMap ℚ LaurentPoly2) 4,
      ← (algebraMap ℚ LaurentPoly2).map_pow, ← (algebraMap ℚ LaurentPoly2).map_pow,
      ← (algebraMap ℚ LaurentPoly2).map_pow, ← (algebraMap ℚ LaurentPoly2).map_mul,
      ← (algebraMap ℚ LaurentPoly2).map_mul]
    congr 1; ring
  have h4_pos : 0 < (Q 0 * Q 1 * Q 2 * Q 3).coeff (0, 0) := by
    rw [show Q 0 * Q 1 * Q 2 * Q 3 = ∏ j : Fin 4, Q (Fin.castLE le_rfl j) by
      rw [Fin.prod_univ_four]; rfl, hQ4, hP4_prod]
    have h0 : 0 < (algebraMap ℚ LaurentPoly2 (F.coeff u ^ 4 * 4 ^ u 0 * 4 ^ u 1)).coeff (0, 0) := by
      rw [coeff_algebraMap, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; positivity
    exact lt_of_lt_of_le h0 (hR4.coeff_add_le_left (0, 0))
  exact ⟨h01, ⟨_, h2_mem, le_rfl, by omega⟩, h3_red, h4_pos⟩

private lemma hasNonnegTerm_pow {X : LaurentPoly2} (hnn : IsNonnegLaurent X)
    (ht : ∃ p ∈ X.coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2) (k : ℕ) :
    ∃ p ∈ (X ^ k).coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨(0, 0), by simp [← lmon_zero_zero], le_rfl, le_rfl⟩
  · obtain ⟨p, hp, ha, hb⟩ := ht
    exact ⟨k • p, hnn.mem_support_pow hp k hk, nsmul_nonneg ha k, nsmul_nonneg hb k⟩

/-- **Sharp `A₁ × A₁` reductivity classification**: for symmetric non-constant non-negative `Φ`
and non-constant non-negative `F`, the `A₁ × A₁` invariant `T` is reductive iff `T` is
non-constant. -/
theorem isReductiveLaurent_a1a1_iff_not_isConst {Φ : MvPolynomial (Fin 4) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c) :
    IsReductiveLaurent (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F) ↔
      ∀ c : ℚ, finiteTypeInvariantLaurent a1a1LaurentClusters Φ F ≠
        algebraMap ℚ LaurentPoly2 c := by
  set T := finiteTypeInvariantLaurent a1a1LaurentClusters Φ F
  constructor
  · intro hred c hc
    obtain ⟨_, p, hp, _, _, hpne⟩ := (isReductiveLaurent_iff _).mp hred
    rw [hc, Finsupp.mem_support_iff, coeff_algebraMap] at hp
    split_ifs at hp with h0 <;> [exact hpne h0.symm; exact hp rfl]
  · intro hTnc
    have htab := a1a1LaurentClusters_isNonneg
    have hGnn : ∀ j : Fin 4, IsNonnegLaurent (eval2Laurent F (a1a1LaurentClusters j)) := fun j ↦
      isNonnegLaurent_eval2Laurent hfnn (htab j).1 (htab j).2
    let G : Fin 4 → LaurentPoly2 := fun j ↦ eval2Laurent F (a1a1LaurentClusters j)
    let Q : Fin 4 → LaurentPoly2 := fun j ↦ G (a1a1ClusterSeq j)
    by_cases hnonconst_mon : ∃ s ∈ Φ.support, ∃ i j : Fin 4, s i ≠ s j
    · obtain ⟨s, hs, hdiff⟩ := hnonconst_mon
      obtain ⟨s', hs', hanti, _, hdiff'⟩ :=
        exists_antitone_monomial_of_isSymmetric hΦsym a1a1ClusterSeq_bijective hs
      have hc : 0 < Φ.coeff s' :=
        lt_of_le_of_ne (hΦnn s') (MvPolynomial.mem_support_iff.mp hs').symm
      obtain ⟨hQ0_red, hQ01_term, hQ013_red, hQ4_pos⟩ := a1a1_prefix_support_and_reductive hfnn hfnc
      have hQ01_nn : IsNonnegLaurent (Q 0 * Q 1) := (hGnn _).mul (hGnn _)
      have hQ013_nn : IsNonnegLaurent (Q 0 * Q 1 * Q 2) := hQ01_nn.mul (hGnn _)
      have hQ4_nn : IsNonnegLaurent (Q 0 * Q 1 * Q 2 * Q 3) := hQ013_nn.mul (hGnn _)
      let α : Fin 4 → ℕ := fun i ↦ s' (a1a1ClusterSeq i)
      have hle01 : α 1 ≤ α 0 := hanti (by decide : (0 : Fin 4) ≤ 1)
      have hle12 : α 2 ≤ α 1 := hanti (by decide : (1 : Fin 4) ≤ 2)
      have hle23 : α 3 ≤ α 2 := hanti (by decide : (2 : Fin 4) ≤ 3)
      by_cases h01_or_32 : 0 < α 0 - α 1 ∨ 0 < α 2 - α 3
      · refine split_monomial_reductive a1a1LaurentClusters htab hΦnn hs' hfnn ?_
        have hperm_prod : (∏ i : Fin 4, G i ^ s' i) = ∏ i : Fin 4, Q i ^ α i := by
          rw [Fin.prod_univ_four, Fin.prod_univ_four]; simp only [Q, α, a1a1ClusterSeq_apply]; ring
        have hα0 : α 0 - α 1 + (α 1 - α 2) + (α 2 - α 3) + α 3 = α 0 := by omega
        have hα1 : α 1 - α 2 + (α 2 - α 3) + α 3 = α 1 := by omega
        have hα2 : α 2 - α 3 + α 3 = α 2 := by omega
        have htele : (∏ i : Fin 4, Q i ^ α i) = Q 0 ^ (α 0 - α 1) *
            (Q 0 * Q 1) ^ (α 1 - α 2) * (Q 0 * Q 1 * Q 2) ^ (α 2 - α 3) *
            (Q 0 * Q 1 * Q 2 * Q 3) ^ α 3 := by
          rw [Fin.prod_univ_four]; simp only [mul_pow]
          calc Q 0 ^ α 0 * Q 1 ^ α 1 * Q 2 ^ α 2 * Q 3 ^ α 3
              = (Q 0 ^ (α 0 - α 1) * Q 0 ^ (α 1 - α 2) * Q 0 ^ (α 2 - α 3) * Q 0 ^ α 3) *
                  (Q 1 ^ (α 1 - α 2) * Q 1 ^ (α 2 - α 3) * Q 1 ^ α 3) *
                  (Q 2 ^ (α 2 - α 3) * Q 2 ^ α 3) * Q 3 ^ α 3 := by
                simp only [← pow_add, hα0, hα1, hα2]
            _ = _ := by ring
        rw [hperm_prod, htele]
        have ht0 := hasNonnegTerm_pow (hGnn _)
          (let ⟨_, p, hp, ha, hb, _⟩ := (isReductiveLaurent_iff _).mp hQ0_red; ⟨p, hp, ha, hb⟩)
        have ht1 := hasNonnegTerm_pow hQ01_nn hQ01_term
        have ht2 := hasNonnegTerm_pow hQ013_nn
          (let ⟨_, p, hp, ha, hb, _⟩ := (isReductiveLaurent_iff _).mp hQ013_red; ⟨p, hp, ha, hb⟩)
        have ht3 := hasNonnegTerm_pow hQ4_nn
          ⟨(0, 0), Finsupp.mem_support_iff.mpr hQ4_pos.ne', le_rfl, le_rfl⟩
        rcases h01_or_32 with h0 | h2
        · exact (((hQ0_red.pow _ h0).mul_nonneg_of_hasNonnegTerm
              (hQ01_nn.pow _) (ht1 _)).mul_nonneg_of_hasNonnegTerm
            (hQ013_nn.pow _) (ht2 _)).mul_nonneg_of_hasNonnegTerm (hQ4_nn.pow _) (ht3 _)
        · rw [show Q 0 ^ (α 0 - α 1) * (Q 0 * Q 1) ^ (α 1 - α 2) * (Q 0 * Q 1 * Q 2) ^ (α 2 - α 3) *
              (Q 0 * Q 1 * Q 2 * Q 3) ^ α 3 = (Q 0 * Q 1 * Q 2) ^ (α 2 - α 3) *
              Q 0 ^ (α 0 - α 1) * (Q 0 * Q 1) ^ (α 1 - α 2) *
              (Q 0 * Q 1 * Q 2 * Q 3) ^ α 3 by ring]
          exact (((hQ013_red.pow _ h2).mul_nonneg_of_hasNonnegTerm ((hGnn _).pow _)
              (ht0 _)).mul_nonneg_of_hasNonnegTerm
            (hQ01_nn.pow _) (ht1 _)).mul_nonneg_of_hasNonnegTerm (hQ4_nn.pow _) (ht3 _)
      · push Not at h01_or_32
        have hα01 : α 0 = α 1 := by omega
        have hα32 : α 2 = α 3 := by omega
        have hα13 : 0 < α 1 - α 2 := by
          obtain ⟨i, j, hij⟩ := hdiff' hdiff
          have hne12 : α 1 ≠ α 2 := fun heq ↦ hij (by
            have h0s : s' 0 = s' 1 := by simpa [α, a1a1ClusterSeq_apply] using hα01
            have h2s : s' 2 = s' 3 := by simpa [α, a1a1ClusterSeq_apply] using hα32.symm
            have h1s : s' 1 = s' 2 := by simpa [α, a1a1ClusterSeq_apply] using heq.trans hα32
            have hconst : ∀ k : Fin 4, s' k = s' 0 := fun k ↦ match k with
              | 0 => rfl | 1 => h0s.symm | 2 => (h0s.trans h1s).symm
              | 3 => ((h0s.trans h1s).trans h2s).symm
            exact (hconst i).trans (hconst j).symm)
          omega
        let a : ℕ := α 1 - α 2; let b : ℕ := α 2
        let s'' : Fin 4 →₀ ℕ := s'.embDomain (Equiv.swap (1 : Fin 4) 3).toEmbedding
        obtain ⟨hcoeff_eq, hs''_val⟩ := permMonomial_props hΦsym (Equiv.swap 1 3) s'
        have hs'_eq : s' 0 = a + b ∧ s' 1 = a + b ∧ s' 2 = b ∧ s' 3 = b := by
          have h0 : α 0 = s' 0 := by simp [α, a1a1ClusterSeq_apply]
          have h1 : α 1 = s' 1 := by simp [α, a1a1ClusterSeq_apply]
          have h2 : α 2 = s' 3 := by simp [α, a1a1ClusterSeq_apply]
          have h3 : α 3 = s' 2 := by simp [α, a1a1ClusterSeq_apply]
          dsimp only [a, b]; omega
        have hs''_eq : s'' 0 = a + b ∧ s'' 1 = b ∧ s'' 2 = b ∧ s'' 3 = a + b := by
          have h0 := hs''_val 0; have h1 := hs''_val 3; have h2 := hs''_val 2; have h3 := hs''_val 1
          change s'' 0 = s' 0 at h0; change s'' 1 = s' 3 at h1
          change s'' 2 = s' 2 at h2; change s'' 3 = s' 1 at h3; omega
        have hsne_pair : s' ≠ s'' := fun heq ↦ by
          have h1 := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) heq
          rw [hs'_eq.2.1, hs''_eq.2.1] at h1; dsimp only [a] at h1; omega
        let Φ' :=
          Φ - (MvPolynomial.monomial s' (Φ.coeff s') + MvPolynomial.monomial s'' (Φ.coeff s'))
        have hΦ'nn : ∀ t, 0 ≤ Φ'.coeff t := fun t ↦ by
          rw [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          by_cases ht1 : s' = t <;> by_cases ht2 : s'' = t
          · exact (hsne_pair (ht1.trans ht2.symm)).elim
          · subst ht1; simp [ht2]
          · subst ht2; rw [ite_eq_right_iff.mpr fun h ↦ (ht1 h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hcoeff_eq]; simp
          · simp [ht1, ht2, hΦnn t]
        have hTeq : T = finiteTypeInvariantLaurent a1a1LaurentClusters
              (MvPolynomial.monomial s' (Φ.coeff s') + MvPolynomial.monomial s'' (Φ.coeff s')) F +
            finiteTypeInvariantLaurent a1a1LaurentClusters Φ' F := by
          simp only [T, finiteTypeInvariantLaurent_apply]
          conv_lhs => rw [show Φ = (MvPolynomial.monomial s' (Φ.coeff s') +
            MvPolynomial.monomial s'' (Φ.coeff s')) + Φ' by simp [Φ'], map_add]
        rw [hTeq]; refine IsReductiveLaurent.add_nonneg ?_
          (isNonnegLaurent_finiteTypeInvariantLaurent htab hΦ'nn hfnn)
        let P₄ : LaurentPoly2 := G 0 * G 1 * G 3 * G 2
        have hm1 : finiteTypeInvariantLaurent a1a1LaurentClusters
              (MvPolynomial.monomial s' (Φ.coeff s')) F =
            Φ.coeff s' • ((G 0 * G 1) ^ a * P₄ ^ b) := by
          rw [finiteTypeInvariantLaurent_monomial, Fin.prod_univ_four,
            hs'_eq.1, hs'_eq.2.1, hs'_eq.2.2.1, hs'_eq.2.2.2]
          congr 1; simp only [P₄, pow_add]; ring
        have hm2 : finiteTypeInvariantLaurent a1a1LaurentClusters
              (MvPolynomial.monomial s'' (Φ.coeff s')) F =
            Φ.coeff s' • ((G 0 * G 3) ^ a * P₄ ^ b) := by
          rw [finiteTypeInvariantLaurent_monomial, Fin.prod_univ_four,
            hs''_eq.1, hs''_eq.2.1, hs''_eq.2.2.1, hs''_eq.2.2.2]
          congr 1; simp only [P₄, pow_add]; ring
        rw [finiteTypeInvariantLaurent_apply, map_add, ← finiteTypeInvariantLaurent_apply,
          ← finiteTypeInvariantLaurent_apply, hm1, hm2, ← smul_add, ← add_mul]
        refine IsReductiveLaurent.smul hc ?_
        have hpair_red : IsReductiveLaurent ((G 0 * G 1) ^ a + (G 0 * G 3) ^ a) :=
          (a1a1_pair01_or_pair03_eval2Laurent_isReductiveLaurent hfnn hfnc).elim
            (fun h01r ↦ (h01r.pow a hα13).add_nonneg (((hGnn 0).mul (hGnn 3)).pow a))
            (fun h03r ↦
              IsReductiveLaurent.nonneg_add (((hGnn 0).mul (hGnn 1)).pow a) (h03r.pow a hα13))
        have hP4_eq : P₄ = Q 0 * Q 1 * Q 2 * Q 3 := by simp only [P₄, Q, G, a1a1ClusterSeq_apply]
        have hP4_nn : IsNonnegLaurent (P₄ ^ b) := hP4_eq ▸ hQ4_nn.pow b
        have hP4_0 : 0 < (P₄ ^ b).coeff (0, 0) := by
          rcases Nat.eq_zero_or_pos b with hb0 | hbpos
          · rw [hb0, pow_zero, ← lmon_zero_zero, coeff_lmon]; norm_num
          · have hp := (hP4_eq ▸ hQ4_nn).mem_support_pow
              (Finsupp.mem_support_iff.mpr (hP4_eq ▸ hQ4_pos).ne') b hbpos
            change (b • (0, 0)) ∈ (P₄ ^ b).coeff.support at hp
            simp only [Finsupp.mem_support_iff] at hp
            exact lt_of_le_of_ne ((isNonnegLaurent_iff _).mp hP4_nn (0, 0))
              (Ne.symm (by simpa using hp))
        exact hpair_red.mul_nonneg_of_coeff_zero_pos hP4_nn hP4_0
    · push Not at hnonconst_mon
      have hconst_mon : ∀ s ∈ Φ.support, ∀ j : Fin 4, s j = s 0 :=
        fun s hs j ↦ hnonconst_mon s hs j 0
      have hpow4 : ∀ (s : Fin 4 →₀ ℕ), s ∈ Φ.support →
          (∏ j : Fin 4, G j ^ s j) = (∏ j : Fin 4, G j) ^ s 0 := fun s hs ↦ by
        rw [Fin.prod_univ_four, Fin.prod_univ_four, hconst_mon s hs 1, hconst_mon s hs 2,
          hconst_mon s hs 3]; ring
      by_cases hmultiF : ∃ u₁ ∈ F.support, ∃ u₂ ∈ F.support, u₁ ≠ u₂
      · obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hmultiF
        obtain ⟨s, hs, hsne⟩ := exists_nonzero_coeff Φ hΦnc
        have hs0 : 0 < s 0 :=
          by_contra fun h0 ↦ hsne (by ext j; rw [hconst_mon s hs j]; simp; omega)
        refine split_monomial_reductive a1a1LaurentClusters htab hΦnn hs hfnn ?_
        rw [hpow4 s hs]
        exact (a1a1_multiTerm_prod_isReductiveLaurent hfnn hu₁ hu₂ hne).pow (s 0) hs0
      · push Not at hmultiF
        obtain ⟨u, hu, _⟩ := exists_nonzero_coeff F hfnc
        have hF_eq : F = MvPolynomial.monomial u (F.coeff u) := by
          ext v; rw [MvPolynomial.coeff_monomial]; split_ifs with huv
          · rw [huv]
          · by_contra hv0; exact huv (hmultiF u hu v (MvPolynomial.mem_support_iff.mpr hv0))
        have hprod_eq : (∏ j : Fin 4, G j) =
            algebraMap ℚ LaurentPoly2 (F.coeff u ^ 4 * 4 ^ u 0 * 4 ^ u 1) := by
          have hev : ∀ j : Fin 4, G j =
              F.coeff u • ((a1a1LaurentClusters j).1 ^ u 0 * (a1a1LaurentClusters j).2 ^ u 1) := by
            intro j; dsimp only [G]; conv_lhs => rw [hF_eq]
            rw [eval2Laurent_apply, MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset u
              (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _), Fin.prod_univ_two, Algebra.smul_def]
            rfl
          simp_rw [hev, Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          rw [Finset.prod_pow, Finset.prod_pow, a1a1Cluster_prod4_eq.1, a1a1Cluster_prod4_eq.2,
            ← map_ofNat (algebraMap ℚ LaurentPoly2) 4, ← (algebraMap ℚ LaurentPoly2).map_pow,
            ← (algebraMap ℚ LaurentPoly2).map_pow, ← (algebraMap ℚ LaurentPoly2).map_pow,
            ← (algebraMap ℚ LaurentPoly2).map_mul, ← (algebraMap ℚ LaurentPoly2).map_mul]
          congr 1; ring
        let k : ℚ := F.coeff u ^ 4 * 4 ^ u 0 * 4 ^ u 1
        have hT_const : T = algebraMap ℚ LaurentPoly2 (∑ s ∈ Φ.support, Φ.coeff s * k ^ s 0) := by
          simp only [T, finiteTypeInvariantLaurent_apply]; conv_lhs => rw [Φ.as_sum, map_sum]
          rw [map_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset s (Finset.subset_univ _) _
            (fun _ _ ↦ pow_zero _), hpow4 s hs, hprod_eq,
            ← (algebraMap ℚ LaurentPoly2).map_pow, ← (algebraMap ℚ LaurentPoly2).map_mul]
        exact (hTnc _ hT_const).elim

/-- **Section 4 (`A₁ × A₁` Laurent mutation invariance)**: for symmetric `Φ`,
`laurentToRatFun (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F)` is a Laurent mutation
invariant of `rankTwoMatrix 0 0` iff `finiteTypeInvariantLaurent a1a1LaurentClusters Φ F` is not a
scalar constant. -/
theorem isLaurentMutationInvariant_a1a1_iff {Φ : MvPolynomial (Fin 4) ℚ}
    (hΦsym : MvPolynomial.IsSymmetric Φ) (F : MvPolynomial (Fin 2) ℚ) :
    IsLaurentMutationInvariant (rankTwoMatrix 0 0)
        (laurentToRatFun (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F)) ↔
      ∀ c : ℚ, finiteTypeInvariantLaurent a1a1LaurentClusters Φ F ≠
        algebraMap ℚ LaurentPoly2 c :=
  ⟨fun ⟨⟨hnc, _⟩, _⟩ c hc ↦ hnc ⟨c, (AlgHom.commutes laurentToRatFun c).symm.trans
      (congrArg laurentToRatFun hc.symm)⟩,
    fun hTnc ↦ isLaurentMutationInvariant_of_table le_rfl le_rfl a1a1LaurentClusters
      a1a1Clusters laurentToRatFun_a1a1LaurentClusters a1a1Clusters_properties.1
      a1a1Clusters_properties.2.2.1 a1a1Clusters_properties.2.2.2.1 Φ hΦsym F
      (not_isConstRatFun_laurentToRatFun_of_ne hTnc)⟩

/-- Any bivariate Laurent polynomial independent of `x₂` admits infinitely many positive integer
solutions `(a, k + 1)` to `L(x₁, x₂) = L(a, b)` for `a, b > 0`. -/
theorem infinite_pos_solutions_of_not_dependsOnY {L : LaurentPoly2}
    (hy : ¬ DependsOnY L) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
      laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne') L =
      laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
        (Nat.cast_ne_zero.mpr hb.ne') L}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (a, k + 1))
    (fun _ _ h ↦ by have h2 := congrArg Prod.snd h; dsimp only at h2; omega)
    fun _ ↦ ⟨ha, by omega, laurentEval_eq_of_not_dependsOnY hy _ _ _⟩

/-- Any bivariate Laurent polynomial independent of `x₁` admits infinitely many positive integer
solutions `(k + 1, b)` to `L(x₁, x₂) = L(a, b)` for `a, b > 0`. -/
theorem infinite_pos_solutions_of_not_dependsOnX {L : LaurentPoly2}
    (hx : ¬ DependsOnX L) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
      laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne') L =
      laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
        (Nat.cast_ne_zero.mpr hb.ne') L}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (k + 1, b))
    (fun _ _ h ↦ by have h1 := congrArg Prod.fst h; dsimp only at h1; omega)
    fun _ ↦ ⟨by omega, hb, laurentEval_eq_of_not_dependsOnX hx _ _ _⟩

/-- **Sharp `A₁ × A₁` Diophantine classification**: `T(x₁, x₂) = T(a, b)` has finitely many positive
integer solutions iff `T` depends genuinely on both `x₁` and `x₂`. -/
theorem finite_pos_solutions_a1a1_iff {Φ : MvPolynomial (Fin 4) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
      laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne')
        (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F) =
      laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
        (Nat.cast_ne_zero.mpr hb.ne')
        (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F)}.Finite ↔
      DependsOnX (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F) ∧
        DependsOnY (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F) := by
  set T := finiteTypeInvariantLaurent a1a1LaurentClusters Φ F
  constructor
  · intro hfin; constructor
    · by_contra hnx; exact (infinite_pos_solutions_of_not_dependsOnX hnx ha hb) hfin
    · by_contra hny; exact (infinite_pos_solutions_of_not_dependsOnY hny ha hb) hfin
  · rintro ⟨hx, hy⟩
    have hnc : ∀ c : ℚ, T ≠ algebraMap ℚ LaurentPoly2 c := fun c hc ↦ by
      obtain ⟨p, hp, hp1⟩ := (dependsOnX_iff _).mp hx
      rw [hc, Finsupp.mem_support_iff, coeff_algebraMap] at hp
      split_ifs at hp with h0 <;> [exact hp1 (by rw [← h0]); exact hp rfl]
    exact finite_pos_solutions_of_isReductiveLaurent
      ((isReductiveLaurent_a1a1_iff_not_isConst hΦnn hΦnc hΦsym hfnn hfnc).mpr hnc) hx hy _

end SharpA1A1

/-! ### 5. Sharp Corollary 4.6 (Over `ℚ_{≥ 0}` and `ℤ_{≥ 0}`) -/

section CorollaryFourSix

private def AllGeOne (L : LaurentPoly2) : Prop := ∀ p ∈ L.coeff.support, 1 ≤ L.coeff p

private lemma AllGeOne.isNonneg {L : LaurentPoly2} (h : AllGeOne L) : IsNonnegLaurent L :=
  (isNonnegLaurent_iff L).mpr fun p ↦ if hp : p ∈ L.coeff.support then by linarith [h p hp]
    else by rw [Finsupp.notMem_support_iff.mp hp]

private lemma allGeOne_lmon (a b : ℤ) : AllGeOne (lmon a b) := fun p hp ↦ by
  rw [mem_support_lmon.mp hp, coeff_lmon, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private lemma allGeOne_natMul_lmon {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    AllGeOne ((n : LaurentPoly2) * lmon a b) := fun p hp ↦ by
  rw [Finsupp.mem_support_iff, coeff_natCast_mul_lmon] at hp
  rw [coeff_natCast_mul_lmon]; split_ifs at hp ⊢ <;> [exact_mod_cast hn; exact (hp rfl).elim]

private lemma AllGeOne.add {L₁ L₂ : LaurentPoly2} (h₁ : AllGeOne L₁) (h₂ : AllGeOne L₂) :
    AllGeOne (L₁ + L₂) := fun p hp ↦ by
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hp
  by_cases hp1 : p ∈ L₁.coeff.support
  · exact le_trans (h₁ p hp1) (h₂.isNonneg.coeff_add_le_left p)
  · exact le_trans (h₂ p (Finsupp.mem_support_iff.mpr fun h0 ↦ by
      rw [Finsupp.notMem_support_iff.mp hp1, h0, add_zero] at hp; exact hp rfl))
      (h₁.isNonneg.coeff_add_le_right p)

private lemma AllGeOne.mul {L₁ L₂ : LaurentPoly2} (h₁ : AllGeOne L₁) (h₂ : AllGeOne L₂) :
    AllGeOne (L₁ * L₂) := fun p hp ↦ by
  classical
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hp
  have hex : ∃ p₁ ∈ L₁.coeff.support, ∃ p₂ ∈ L₂.coeff.support, p₁ + p₂ = p := by
    by_contra hnone; push Not at hnone
    exact hp (Finset.sum_eq_zero fun p₁ hp₁ ↦ Finset.sum_eq_zero fun p₂ hp₂ ↦
      ite_eq_right_iff.mpr fun heq ↦ (hnone p₁ hp₁ p₂ hp₂ heq).elim)
  obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hex
  have ha := h₁ p₁ hp₁; have hb := h₂ p₂ hp₂
  exact le_trans (by nlinarith) (h₁.isNonneg.coeff_mul_ge h₂.isNonneg p₁ p₂)

private lemma AllGeOne.pow {L : LaurentPoly2} (h : AllGeOne L) : ∀ n : ℕ, AllGeOne (L ^ n)
  | 0 => by rw [pow_zero, ← lmon_zero_zero]; exact allGeOne_lmon 0 0
  | n + 1 => by rw [pow_succ]; exact (h.pow n).mul h

private lemma allGeOne_finiteTypeInvariantLaurent {m : ℕ}
    {table : Fin m → LaurentPoly2 × LaurentPoly2}
    (htab : ∀ i : Fin m, AllGeOne (table i).1 ∧ AllGeOne (table i).2)
    {Φ : MvPolynomial (Fin m) ℚ} (hΦ : ∀ s ∈ Φ.support, 1 ≤ Φ.coeff s)
    {F : MvPolynomial (Fin 2) ℚ} (hF : ∀ s ∈ F.support, 1 ≤ F.coeff s) :
    AllGeOne (finiteTypeInvariantLaurent table Φ F) := by
  classical
  have h1 : AllGeOne 1 := lmon_zero_zero ▸ allGeOne_lmon 0 0
  have h0 : AllGeOne 0 := fun p hp ↦ by simp at hp
  have hsmul : ∀ {c : ℚ} {L : LaurentPoly2}, 1 ≤ c → AllGeOne L → AllGeOne (c • L) := by
    intro c L hc hL p hp; rw [Finsupp.mem_support_iff] at hp
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hp ⊢
    exact one_le_mul_of_one_le_of_one_le hc
      (hL p (Finsupp.mem_support_iff.mpr fun h0' ↦ hp (by rw [h0', mul_zero])))
  have hevF : ∀ i : Fin m, AllGeOne (eval2Laurent F (table i)) := fun i ↦ by
    rw [eval2Laurent_apply, F.as_sum, map_sum]
    refine Finset.sum_induction _ AllGeOne (fun _ _ ↦ AllGeOne.add) h0 fun s hs ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset s (Finset.subset_univ _) _
      (fun _ _ ↦ pow_zero _), Fin.prod_univ_two, ← Algebra.smul_def]
    exact hsmul (hF s hs) (((htab i).1.pow _).mul ((htab i).2.pow _))
  rw [finiteTypeInvariantLaurent_apply, Φ.as_sum, map_sum]
  refine Finset.sum_induction _ AllGeOne (fun _ _ ↦ AllGeOne.add) h0 fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset s (Finset.subset_univ _) _
    (fun _ _ ↦ pow_zero _), ← Algebra.smul_def]
  exact hsmul (hΦ s hs)
    (Finset.prod_induction _ AllGeOne (fun _ _ ↦ AllGeOne.mul) h1 fun i _ ↦ (hevF i).pow _)

private lemma a1a1LaurentClusters_allGeOne (i : Fin 4) :
    AllGeOne (a1a1LaurentClusters i).1 ∧ AllGeOne (a1a1LaurentClusters i).2 := by
  have hl := allGeOne_lmon; have hm := allGeOne_natMul_lmon (n := 2) (by decide)
  fin_cases i <;> rw [a1a1LaurentClusters_apply]
  exacts [⟨hl 1 0, hl 0 1⟩, ⟨hm (-1) 0, hl 0 1⟩, ⟨hm (-1) 0, hm 0 (-1)⟩, ⟨hl 1 0, hm 0 (-1)⟩]

private lemma a2LaurentClusters_allGeOne (i : Fin 10) :
    AllGeOne (a2LaurentClusters i).1 ∧ AllGeOne (a2LaurentClusters i).2 := by
  have hl := allGeOne_lmon; have h1 : AllGeOne 1 := lmon_zero_zero ▸ hl 0 0
  have ha := (hl 1 0).add h1; have hb := (hl 0 1).add h1
  have hc := ((hl 1 0).add (hl 0 1)).add h1
  fin_cases i <;> rw [a2LaurentClusters_apply]
  exacts [⟨hl 1 0, hl 0 1⟩, ⟨(hl (-1) 0).mul hb, hl 0 1⟩,
    ⟨(hl (-1) 0).mul hb, (hl (-1) (-1)).mul hc⟩, ⟨(hl 0 (-1)).mul ha, (hl (-1) (-1)).mul hc⟩,
    ⟨(hl 0 (-1)).mul ha, hl 1 0⟩, ⟨hl 0 1, hl 1 0⟩, ⟨hl 0 1, (hl (-1) 0).mul hb⟩,
    ⟨(hl (-1) (-1)).mul hc, (hl (-1) 0).mul hb⟩, ⟨(hl (-1) (-1)).mul hc, (hl 0 (-1)).mul ha⟩,
    ⟨hl 1 0, (hl 0 (-1)).mul ha⟩]

private lemma b2LaurentClusters_allGeOne (i : Fin 6) :
    AllGeOne (b2LaurentClusters i).1 ∧ AllGeOne (b2LaurentClusters i).2 := by
  have hl := allGeOne_lmon; have h1 : AllGeOne 1 := lmon_zero_zero ▸ hl 0 0
  have ha := (hl 1 0).add h1; have hb := (hl 0 2).add h1
  have hm' := ((hl 0 2).add (hl 1 0)).add h1
  have hn := (((hl 0 2).add (hl 2 0)).add (allGeOne_natMul_lmon (n := 2) (by decide) 1 0)).add h1
  fin_cases i <;> rw [b2LaurentClusters_apply]
  exacts [⟨hl 1 0, hl 0 1⟩, ⟨(hl (-1) 0).mul hb, hl 0 1⟩,
    ⟨(hl (-1) 0).mul hb, (hl (-1) (-1)).mul hm'⟩, ⟨(hl (-1) (-2)).mul hn, (hl (-1) (-1)).mul hm'⟩,
    ⟨(hl (-1) (-2)).mul hn, (hl 0 (-1)).mul ha⟩, ⟨hl 1 0, (hl 0 (-1)).mul ha⟩]

private lemma g2LaurentClusters_allGeOne (i : Fin 8) :
    AllGeOne (g2LaurentClusters i).1 ∧ AllGeOne (g2LaurentClusters i).2 := by
  have hl := allGeOne_lmon; have h1 : AllGeOne 1 := lmon_zero_zero ▸ hl 0 0
  have hm2 := allGeOne_natMul_lmon (n := 2) (by decide)
  have hm3 := allGeOne_natMul_lmon (n := 3) (by decide)
  have ha := (hl 1 0).add h1; have hb := (hl 0 3).add h1
  have hm' := ((hl 0 3).add (hl 1 0)).add h1
  have hn := (((hl 0 3).add (hl 2 0)).add (hm2 1 0)).add h1
  have hp := ((((hl 0 3).add (hl 3 0)).add (hm3 2 0)).add (hm3 1 0)).add h1
  have hq := ((((((hl 0 6).add (hm3 1 3)).add (hm2 0 3)).add (hl 3 0)).add
    (hm3 2 0)).add (hm3 1 0)).add h1
  fin_cases i <;> rw [g2LaurentClusters_apply]
  exacts [⟨hl 1 0, hl 0 1⟩, ⟨(hl (-1) 0).mul hb, hl 0 1⟩,
    ⟨(hl (-1) 0).mul hb, (hl (-1) (-1)).mul hm'⟩, ⟨(hl (-2) (-3)).mul hq, (hl (-1) (-1)).mul hm'⟩,
    ⟨(hl (-2) (-3)).mul hq, (hl (-1) (-2)).mul hn⟩, ⟨(hl (-1) (-3)).mul hp, (hl (-1) (-2)).mul hn⟩,
    ⟨(hl (-1) (-3)).mul hp, (hl 0 (-1)).mul ha⟩, ⟨hl 1 0, (hl 0 (-1)).mul ha⟩]

private lemma nonneg_of_one_le_support {ι : Type*} {P : MvPolynomial ι ℚ}
    (h1 : ∀ s ∈ P.support, 1 ≤ P.coeff s) (s : ι →₀ ℕ) : 0 ≤ P.coeff s := by
  by_cases hs : s ∈ P.support <;> [linarith [h1 s hs]; simp [MvPolynomial.notMem_support_iff.mp hs]]

private lemma min_le_floor_of_reductive {L : LaurentPoly2} (hred : IsReductiveLaurent L)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ p ∈ L.coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ (0, 0) ∧
      ∀ {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂),
        laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
          (Nat.cast_ne_zero.mpr hx₂.ne') L =
        laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
          (Nat.cast_ne_zero.mpr hb.ne') L →
        min x₁ x₂ ≤ Nat.floor (laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
          (Nat.cast_ne_zero.mpr hb.ne') L / L.coeff p) :=
  let ⟨hnn, p, hp, hp1, hp2, hpne⟩ := (isReductiveLaurent_iff _).mp hred
  ⟨p, hp, hp1, hp2, hpne, fun hx₁ hx₂ heq ↦
    min_le_floor_of_isReductiveLaurent hnn hp hp1 hp2 hpne hx₁ hx₂ heq⟩

private lemma min_le_floor_of_reductive_one_le {L : LaurentPoly2}
    (hred : IsReductiveLaurent L) (hall : AllGeOne L)
    {a b x₁ x₂ : ℕ} (ha : 0 < a) (hb : 0 < b) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (heq : laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne') L =
      laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
        (Nat.cast_ne_zero.mpr hb.ne') L) :
    min x₁ x₂ ≤ Nat.floor (laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
      (Nat.cast_ne_zero.mpr hb.ne') L) :=
  let ⟨hnn, p, hp, hp1, hp2, hpne⟩ := (isReductiveLaurent_iff _).mp hred
  min_le_floor_of_isReductiveLaurent_of_one_le hnn hp hp1 hp2 hpne (hall p hp) hx₁ hx₂ heq

/-- **Sharp Corollary 4.6 (`A₂`, over `ℚ_{≥ 0}`)**: `min x₁ x₂ ≤ ⌊T(a, b) / c⌋`. -/
theorem min_le_floor_of_a2_eq {Φ : MvPolynomial (Fin 10) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ p ∈ (finiteTypeInvariantLaurent a2LaurentClusters Φ F).coeff.support,
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ (0, 0) ∧ ∀ {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂),
        laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
          (Nat.cast_ne_zero.mpr hx₂.ne') (finiteTypeInvariantLaurent a2LaurentClusters Φ F) =
        laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
          (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent a2LaurentClusters Φ F) →
        min x₁ x₂ ≤ Nat.floor (laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
          (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent a2LaurentClusters Φ F) /
          (finiteTypeInvariantLaurent a2LaurentClusters Φ F).coeff p) :=
  min_le_floor_of_reductive (isReductiveLaurent_a2 hΦnn hΦnc hΦsym hfnn hfnc) ha hb

/-- **Sharp Corollary 4.6 (`B₂`, over `ℚ_{≥ 0}`)**: `min x₁ x₂ ≤ ⌊T(a, b) / c⌋`. -/
theorem min_le_floor_of_b2_eq {Φ : MvPolynomial (Fin 6) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ p ∈ (finiteTypeInvariantLaurent b2LaurentClusters Φ F).coeff.support,
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ (0, 0) ∧ ∀ {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂),
        laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
          (Nat.cast_ne_zero.mpr hx₂.ne') (finiteTypeInvariantLaurent b2LaurentClusters Φ F) =
        laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
          (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent b2LaurentClusters Φ F) →
        min x₁ x₂ ≤ Nat.floor (laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
          (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent b2LaurentClusters Φ F) /
          (finiteTypeInvariantLaurent b2LaurentClusters Φ F).coeff p) :=
  min_le_floor_of_reductive (isReductiveLaurent_b2 hΦnn hΦnc hΦsym hfnn hfnc) ha hb

/-- **Sharp Corollary 4.6 (`G₂`, over `ℚ_{≥ 0}`)**: `min x₁ x₂ ≤ ⌊T(a, b) / c⌋`. -/
theorem min_le_floor_of_g2_eq {Φ : MvPolynomial (Fin 8) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ p ∈ (finiteTypeInvariantLaurent g2LaurentClusters Φ F).coeff.support,
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ (0, 0) ∧ ∀ {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂),
        laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
          (Nat.cast_ne_zero.mpr hx₂.ne') (finiteTypeInvariantLaurent g2LaurentClusters Φ F) =
        laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
          (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent g2LaurentClusters Φ F) →
        min x₁ x₂ ≤ Nat.floor (laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
          (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent g2LaurentClusters Φ F) /
          (finiteTypeInvariantLaurent g2LaurentClusters Φ F).coeff p) :=
  min_le_floor_of_reductive (isReductiveLaurent_g2 hΦnn hΦnc hΦsym hfnn hfnc) ha hb

/-- **Sharp Corollary 4.6 (`A₁ × A₁`, over `ℚ_{≥ 0}`)**: for non-constant `T`,
`min x₁ x₂ ≤ ⌊T(a, b) / c⌋`. -/
theorem min_le_floor_of_a1a1_eq {Φ : MvPolynomial (Fin 4) ℚ}
    (hΦnn : ∀ s, 0 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hfnn : ∀ s, 0 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c)
    (hTnc : ∀ c : ℚ, finiteTypeInvariantLaurent a1a1LaurentClusters Φ F ≠
      algebraMap ℚ LaurentPoly2 c)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ p ∈ (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F).coeff.support,
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p ≠ (0, 0) ∧ ∀ {x₁ x₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂),
        laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
          (Nat.cast_ne_zero.mpr hx₂.ne') (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F) =
        laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
          (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F) →
        min x₁ x₂ ≤ Nat.floor (laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
          (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F) /
          (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F).coeff p) :=
  min_le_floor_of_reductive
    ((isReductiveLaurent_a1a1_iff_not_isConst hΦnn hΦnc hΦsym hfnn hfnc).mpr hTnc) ha hb

/-- **Sharp Corollary 4.6 (`A₂`, integer / `≥ 1` coefficients)**: `min x₁ x₂ ≤ ⌊T(a, b)⌋`. -/
theorem min_le_floor_of_a2_eq_of_one_le {Φ : MvPolynomial (Fin 10) ℚ}
    (hΦ1 : ∀ s ∈ Φ.support, 1 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hf1 : ∀ s ∈ F.support, 1 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c)
    {a b x₁ x₂ : ℕ} (ha : 0 < a) (hb : 0 < b) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (heq : laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne') (finiteTypeInvariantLaurent a2LaurentClusters Φ F) =
      laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
        (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent a2LaurentClusters Φ F)) :
    min x₁ x₂ ≤ Nat.floor (laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
      (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent a2LaurentClusters Φ F)) :=
  min_le_floor_of_reductive_one_le
    (isReductiveLaurent_a2 (nonneg_of_one_le_support hΦ1) hΦnc hΦsym
      (nonneg_of_one_le_support hf1) hfnc)
    (allGeOne_finiteTypeInvariantLaurent a2LaurentClusters_allGeOne hΦ1 hf1) ha hb hx₁ hx₂ heq

/-- **Sharp Corollary 4.6 (`B₂`, integer / `≥ 1` coefficients)**: `min x₁ x₂ ≤ ⌊T(a, b)⌋`. -/
theorem min_le_floor_of_b2_eq_of_one_le {Φ : MvPolynomial (Fin 6) ℚ}
    (hΦ1 : ∀ s ∈ Φ.support, 1 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hf1 : ∀ s ∈ F.support, 1 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c)
    {a b x₁ x₂ : ℕ} (ha : 0 < a) (hb : 0 < b) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (heq : laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne') (finiteTypeInvariantLaurent b2LaurentClusters Φ F) =
      laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
        (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent b2LaurentClusters Φ F)) :
    min x₁ x₂ ≤ Nat.floor (laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
      (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent b2LaurentClusters Φ F)) :=
  min_le_floor_of_reductive_one_le
    (isReductiveLaurent_b2 (nonneg_of_one_le_support hΦ1) hΦnc hΦsym
      (nonneg_of_one_le_support hf1) hfnc)
    (allGeOne_finiteTypeInvariantLaurent b2LaurentClusters_allGeOne hΦ1 hf1) ha hb hx₁ hx₂ heq

/-- **Sharp Corollary 4.6 (`G₂`, integer / `≥ 1` coefficients)**: `min x₁ x₂ ≤ ⌊T(a, b)⌋`. -/
theorem min_le_floor_of_g2_eq_of_one_le {Φ : MvPolynomial (Fin 8) ℚ}
    (hΦ1 : ∀ s ∈ Φ.support, 1 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hf1 : ∀ s ∈ F.support, 1 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c)
    {a b x₁ x₂ : ℕ} (ha : 0 < a) (hb : 0 < b) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (heq : laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne') (finiteTypeInvariantLaurent g2LaurentClusters Φ F) =
      laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
        (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent g2LaurentClusters Φ F)) :
    min x₁ x₂ ≤ Nat.floor (laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
      (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent g2LaurentClusters Φ F)) :=
  min_le_floor_of_reductive_one_le
    (isReductiveLaurent_g2 (nonneg_of_one_le_support hΦ1) hΦnc hΦsym
      (nonneg_of_one_le_support hf1) hfnc)
    (allGeOne_finiteTypeInvariantLaurent g2LaurentClusters_allGeOne hΦ1 hf1) ha hb hx₁ hx₂ heq

/-- **Sharp Corollary 4.6 (`A₁ × A₁`, integer / `≥ 1` coefficients)**: for non-constant `T`,
`min x₁ x₂ ≤ ⌊T(a, b)⌋`. -/
theorem min_le_floor_of_a1a1_eq_of_one_le {Φ : MvPolynomial (Fin 4) ℚ}
    (hΦ1 : ∀ s ∈ Φ.support, 1 ≤ Φ.coeff s) (hΦnc : ∀ c : ℚ, Φ ≠ MvPolynomial.C c)
    (hΦsym : MvPolynomial.IsSymmetric Φ) {F : MvPolynomial (Fin 2) ℚ}
    (hf1 : ∀ s ∈ F.support, 1 ≤ F.coeff s) (hfnc : ∀ c : ℚ, F ≠ MvPolynomial.C c)
    (hTnc : ∀ c : ℚ, finiteTypeInvariantLaurent a1a1LaurentClusters Φ F ≠
      algebraMap ℚ LaurentPoly2 c)
    {a b x₁ x₂ : ℕ} (ha : 0 < a) (hb : 0 < b) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (heq : laurentEval (x₁ : ℚ) (x₂ : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne') (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F) =
      laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
        (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F)) :
    min x₁ x₂ ≤ Nat.floor (laurentEval (a : ℚ) (b : ℚ) (Nat.cast_ne_zero.mpr ha.ne')
      (Nat.cast_ne_zero.mpr hb.ne') (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F)) :=
  min_le_floor_of_reductive_one_le
    ((isReductiveLaurent_a1a1_iff_not_isConst (nonneg_of_one_le_support hΦ1) hΦnc hΦsym
      (nonneg_of_one_le_support hf1) hfnc).mpr hTnc)
    (allGeOne_finiteTypeInvariantLaurent a1a1LaurentClusters_allGeOne hΦ1 hf1) ha hb hx₁ hx₂ heq

end CorollaryFourSix

end Papers.arxiv_2501_09435
