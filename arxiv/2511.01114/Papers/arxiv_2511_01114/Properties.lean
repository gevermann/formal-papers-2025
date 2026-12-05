module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Graf, "Constructing Hall-Littlewood
   Functions via a Deformation of the Bernstein Operator", arXiv:2511.01114 (v1),
   https://arxiv.org/abs/2511.01114v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01114.InnerProduct
public import Papers.arxiv_2511_01114.PropertiesPfaffian
public import Papers.arxiv_2511_01114.RaisingBridge

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# Specializations, Monomial Expansions, and Properties of `B_λ`

Formalizes the Jacobi–Trudi composition specialization of Section 2.3 (`arXiv:2511.01114v1`,
`main.tex` L245–248) and the entire Section 3 (`main.tex` L367–484):
- Proposition 3.1 (`main.tex` L375–393): `Q_λ(X; 0) = B_{λ'}(X; 0)`, `Q_λ(X; 0) = S_λ(X)`,
  `B_λ(X; 0) = S_{λ'}(X)`, `Q_λ(X; -1) = Q'_λ(X)`, and `B_λ(X; -1) = Q'_λ(X)`.
- Corollary 3.2 (`main.tex` L397–407): row and column specializations at `t = 0` (`Q_{(n)}`,
  `B_{(1^n)}`, `B_{(n)}`, `Q_{(1^n)}`).
- Proposition 3.3 (`\label{b_n monomials}`, `main.tex` L411–446): monomial symmetric function
  expansions of `q_n` and `b_n`.
- Section 3.2 & Example 3.4 (`main.tex` L450–483): the `(Q_λ, B_λ, S_λ, S_{λ'})` commuting
  square, explicit degree-`2` formulas in `Λ_R` and `R[x_1, x_2]`, and the inequivalence
  `Q_{λ'} ≠ B_λ` at `λ = (2)`.

## Main declarations
- `Papers.arxiv_2511_01114.schurComp`, `Papers.arxiv_2511_01114.hlQComp_eval_zero_eq_schurComp`,
  `Papers.arxiv_2511_01114.schurComp_partitionToIntList`: Jacobi–Trudi Schur compositions and
  `t = 0` raising-operator specialization.
- `Papers.arxiv_2511_01114.hlQ_eval_zero_eq_hlB_conjugate`,
  `Papers.arxiv_2511_01114.hlQ_eval_neg_one`, `Papers.arxiv_2511_01114.hlB_eval_neg_one`:
  `t = 0` and `t = -1` specializations on partitions.
- `Papers.arxiv_2511_01114.hlQ_indiscrete_zero`, `Papers.arxiv_2511_01114.hlB_ones_zero`,
  `Papers.arxiv_2511_01114.hlB_indiscrete_zero`, `Papers.arxiv_2511_01114.hlQ_ones_zero`:
  single-row and single-column specializations at `t = 0`.
- `Papers.arxiv_2511_01114.qGen_eq_sum_stableMsymm`,
  `Papers.arxiv_2511_01114.bGen_eq_sum_stableMsymm`: monomial expansions of `q_n` and `b_n`.
- `Papers.arxiv_2511_01114.hlQ_ones_two`, `Papers.arxiv_2511_01114.hlB_ones_two`,
  `Papers.arxiv_2511_01114.hlQ_indiscrete_two`, `Papers.arxiv_2511_01114.hlB_indiscrete_two`,
  `Papers.arxiv_2511_01114.specialization_two_hlQ_ones_two`,
  `Papers.arxiv_2511_01114.specialization_two_hlB_indiscrete_two`,
  `Papers.arxiv_2511_01114.specialization_two_hlQ_indiscrete_two`,
  `Papers.arxiv_2511_01114.specialization_two_hlB_ones_two`,
  `Papers.arxiv_2511_01114.hlQ_conjugate_indiscrete_two_ne_hlB_indiscrete_two`: degree-`2`
  symmetric function and two-variable formulas and `Q_{λ'} ≠ B_λ` at `λ = (2)`.

## Source correspondence (`main.tex`)
- Section 2.3 (`arXiv:2511.01114v1`, L245–248): Jacobi–Trudi Schur composition `S_λ`.
- Section 3.1 (`arXiv:2511.01114v1`, L375–446): Propositions 3.1 & 3.3
  and Corollary 3.2.
- Section 3.2 (`arXiv:2511.01114v1`, L450–483): commuting diagram and Example 3.4.

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2511_01114

open TauCeti TauCeti.SymmetricFunction Finset MvPolynomial Equiv
open YoungDiagram (ofPartition)
open scoped Polynomial

private lemma ite_eq_left {α : Type*} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

private lemma ite_eq_right {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) {a b : α} :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

/-! ### 1. Jacobi–Trudi Schur compositions and the `t = 0` raising-operator identity -/

section SchurComposition

/-- Jacobi–Trudi Schur symmetric function `S_v(X) := det(h_{v_i - i + j})_{0 ≤ i, j < v.length}`
for any integer composition `v : List ℤ`, where `qGen R 0 k` is `h_k` for `k ≥ 0` and `0` for
`k < 0`. -/
noncomputable def schurComp (R : Type*) [CommRing R] (v : List ℤ) : SymmetricFunction R :=
  (Matrix.of fun i j : Fin v.length ↦ qGen R (0 : R) (v.get i - (i : ℤ) + (j : ℤ))).det

/-- Definitional unfolding of `schurComp`. -/
theorem schurComp_def (R : Type*) [CommRing R] (v : List ℤ) :
    schurComp R v =
      (Matrix.of fun i j : Fin v.length ↦ qGen R (0 : R) (v.get i - (i : ℤ) + (j : ℤ))).det :=
  (rfl)

/-- Piecewise characterization of `qGen R 0 k` as the integer-indexed complete homogeneous
symmetric function `h_k` (`0` for `k < 0`). -/
theorem qGen_eval_zero_eq_ite (R : Type*) [CommRing R] (k : ℤ) :
    qGen R (0 : R) k =
      if 0 ≤ k then DirectSum.of _ k.toNat (stableHsymm R k.toNat) else 0 := by
  by_cases hk : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk; simp [qGen_eval_zero_nat]
  · simp [qGen_of_neg (0 : R) (not_le.mp hk), hk]

@[simp] theorem schurComp_nil (R : Type*) [CommRing R] : schurComp R [] = 1 := by
  simp [schurComp_def]

@[simp] theorem schurComp_singleton (R : Type*) [CommRing R] (a : ℤ) :
    schurComp R [a] = qGen R (0 : R) a := by
  simp [schurComp_def]

@[simp, grind =] theorem symMap_schurComp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (v : List ℤ) : SchurQ.symMap f (schurComp R v) = schurComp S v := by
  rw [schurComp_def, schurComp_def, RingHom.map_det]
  congr 1; ext i j; simp

/-- Finite-variable specialization of `schurComp R v` yields `det(hsymmInt_{v_i - i + j})`. -/
theorem specialization_schurComp (R : Type*) [CommRing R] (d : ℕ) (v : List ℤ) :
    SymmetricFunction.specialization R d (schurComp R v) =
      (Matrix.of fun i j : Fin v.length ↦
        hsymmInt (Fin d) R (v.get i - (i : ℤ) + (j : ℤ))).det := by
  rw [schurComp_def, AlgHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, qGen_eval_zero_eq_ite]
  by_cases hk : 0 ≤ v.get i - (i : ℤ) + (j : ℤ)
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk
    rw [ite_eq_left hk, hm, Int.toNat_natCast, specialization_of,
      coe_stableSymmetricProj_stableHsymm, hsymmInt_natCast]
  · rw [ite_eq_right hk, map_zero, hsymmInt_of_neg (not_le.mp hk)]

private lemma prod_X_pow_eq_monomial_sum {m : ℕ} (S : Finset (Fin m)) (e : Fin m → ℕ) :
    (∏ i ∈ S, (X i : MvPolynomial (Fin m) ℤ) ^ (e i)) =
      monomial (∑ i ∈ S, Finsupp.single i (e i)) 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private lemma prod_sub_raisePair_eq_sum_powerset {m : ℕ} (U : Finset (RaisePair m)) :
    (∏ p ∈ U, ((X p.1.1 : MvPolynomial (Fin m) ℤ) - X p.1.2)) =
      ∑ S ∈ U.powerset,
        monomial ((∑ p ∈ S, Finsupp.single p.1.2 1) + ∑ p ∈ U \ S, Finsupp.single p.1.1 1)
          ((-1 : ℤ) ^ S.card) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]; intro S hS₁ hS₂
      rcases mem_image.mp hS₂ with ⟨T, _, rfl⟩
      exact ha (mem_powerset.mp hS₁ (mem_insert_self a T))
    have hinj : Set.InjOn (insert a) (U.powerset : Set (Finset (RaisePair m))) :=
      fun S₁ hS₁ S₂ hS₂ heq ↦ by
        have h1 : a ∉ S₁ := fun h ↦ ha (mem_powerset.mp (Finset.mem_coe.mp hS₁) h)
        have h2 : a ∉ S₂ := fun h ↦ ha (mem_powerset.mp (Finset.mem_coe.mp hS₂) h)
        rw [← erase_insert h1, heq, erase_insert h2]
    rw [prod_insert ha, ih, sub_mul, mul_sum, mul_sum, powerset_insert, sum_union hdisj,
      sum_image hinj, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun S hS ↦ ?_
      have haS : a ∉ S := fun h ↦ ha (mem_powerset.mp hS h)
      have hsdiff : insert a U \ S = insert a (U \ S) := by
        ext x; rcases eq_or_ne x a with rfl | hx
        · simp [haS]
        · simp [hx]
      rw [X, monomial_mul_monomial, one_mul, hsdiff, sum_insert (by simp [ha])]
      congr 1; abel_nf
    · refine sum_congr rfl fun S hS ↦ ?_
      have haS : a ∉ S := fun h ↦ ha (mem_powerset.mp hS h)
      have hsdiff : insert a U \ insert a S = U \ S := by
        ext x; rcases eq_or_ne x a with rfl | hx
        · simp [ha]
        · simp [hx]
      rw [X, monomial_mul_monomial, one_mul, ← map_neg (monomial _), sum_insert haS, hsdiff,
        card_insert_of_notMem haS, pow_succ', neg_one_mul, ← add_assoc]

/-- **Composition `t = 0` specialization (`Q_v(X; 0) = S_v(X)`)**: over every commutative ring `R`
and for every integer composition `v : List ℤ`, `hlQComp R 0 v` equals the Jacobi–Trudi Schur
function `schurComp R v`. -/
theorem hlQComp_eval_zero_eq_schurComp (R : Type*) [CommRing R] (v : List ℤ) :
    hlQComp R (0 : R) v = schurComp R v := by
  let m := v.length
  let w : Fin m → ℤ := fun s ↦ v.get s
  let g : (Fin m →₀ ℕ) → SymmetricFunction R := fun d ↦
    ∏ s : Fin m, qGen R (0 : R) (w s + ((m - 1 - (s : ℕ) : ℕ) : ℤ) - (d s : ℤ))
  let Φ : MvPolynomial (Fin m) ℤ → SymmetricFunction R :=
    fun p ↦ ∑ d ∈ p.support, p.coeff d • g d
  have hΦ_sup (p : MvPolynomial (Fin m) ℤ) {S : Finset (Fin m →₀ ℕ)} (hS : p.support ⊆ S) :
      Φ p = ∑ d ∈ S, p.coeff d • g d :=
    sum_subset hS fun d _ hd ↦ by rw [notMem_support_iff.mp hd, zero_smul]
  have hΦ_add (p q : MvPolynomial (Fin m) ℤ) : Φ (p + q) = Φ p + Φ q := by
    classical
    rw [hΦ_sup (p + q) support_add, hΦ_sup p subset_union_left,
      hΦ_sup q subset_union_right, ← sum_add_distrib]
    exact sum_congr rfl fun d _ ↦ by simp [add_smul]
  have hΦ_sum {ι : Type} (T : Finset ι) (f : ι → MvPolynomial (Fin m) ℤ) :
      Φ (∑ x ∈ T, f x) = ∑ x ∈ T, Φ (f x) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp [Φ]
    | @insert a T ha ih => rw [sum_insert ha, sum_insert ha, hΦ_add, ih]
  have hΦ_mon (d : Fin m →₀ ℕ) (c : ℤ) : Φ (monomial d c) = c • g d := by
    rw [hΦ_sup (monomial d c) support_monomial_subset, sum_singleton,
      coeff_monomial, ite_eq_left rfl]
  have hfs_apply (T : Finset (RaisePair m)) (f : RaisePair m → Fin m) (s : Fin m) :
      (∑ p ∈ T, Finsupp.single (f p) (1 : ℕ)) s = ∑ p ∈ T, if f p = s then 1 else 0 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [sum_insert ha, sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
  have hsum_single (T : Finset (Fin m)) (e : Fin m → ℕ) (s : Fin m) :
      (∑ i ∈ T, Finsupp.single i (e i)) s = if s ∈ T then e s else 0 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
      rcases eq_or_ne s a with rfl | hsa
      · simp [ha]
      · simp [hsa, eq_comm]
  have hΦ_alt : Φ (alternant (Fin m) ℤ (fun j : Fin m ↦ m - 1 - (j : ℕ))) = schurComp R v := by
    rw [alternant_def, ← Matrix.det_transpose, Matrix.det_apply', hΦ_sum,
      schurComp_def, ← Matrix.det_transpose, Matrix.det_apply']
    refine sum_congr rfl fun σ _ ↦ ?_
    have hprod_mon : ((Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℤ) *
          (∏ i : Fin m, (X i : MvPolynomial (Fin m) ℤ) ^ (m - 1 - (σ i : ℕ))) =
        monomial (∑ i : Fin m, Finsupp.single i (m - 1 - (σ i : ℕ))) (Perm.sign σ : ℤ) := by
      rw [prod_X_pow_eq_monomial_sum, ← map_intCast (C : ℤ →+* MvPolynomial (Fin m) ℤ),
        C_mul_monomial, mul_one, Int.cast_id]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [hprod_mon, hΦ_mon, zsmul_eq_mul]
    refine congrArg (((Perm.sign σ : ℤ) : SymmetricFunction R) * ·)
      (prod_congr rfl fun s _ ↦ congrArg (qGen R 0) ?_)
    have hds : (∑ i : Fin m, Finsupp.single i (m - 1 - (σ i : ℕ))) s = m - 1 - (σ s : ℕ) := by
      simpa using hsum_single univ (fun i ↦ m - 1 - (σ i : ℕ)) s
    rw [hds]; dsimp only [w, m]; have := s.2; have := (σ s).2; omega
  have hprod_pair : (∏ i : Fin m, ∏ j ∈ Ioi i, ((X i : MvPolynomial (Fin m) ℤ) - X j)) =
      ∏ p : RaisePair m, (X p.1.1 - X p.1.2) := by
    rw [← Finset.prod_sigma univ (fun i : Fin m ↦ Ioi i)
      (fun x ↦ (X x.1 : MvPolynomial (Fin m) ℤ) - X x.2)]
    refine prod_bij (fun x hx ↦ ⟨(x.1, x.2), mem_Ioi.mp (mem_sigma.mp hx).2⟩)
      (fun _ _ ↦ mem_univ _)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases congrArg Subtype.val h; rfl)
      (fun p _ ↦ ⟨⟨p.1.1, p.1.2⟩, mem_sigma.mpr ⟨mem_univ _, mem_Ioi.mpr p.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hΦ_prod : Φ (∏ p : RaisePair m, ((X p.1.1 : MvPolynomial (Fin m) ℤ) - X p.1.2)) =
      hlQComp R (0 : R) v := by
    let M' := raiseBound v + 1
    have hM'_pos : 0 < M' := Nat.succ_pos _
    rw [prod_sub_raisePair_eq_sum_powerset, hΦ_sum,
      hlQComp_eq_sum_of_le (0 : R) v (Nat.le_add_right (raiseBound v) 1)]
    let indCfg : Finset (RaisePair m) → RaiseCfg m M' := fun S p ↦
      if p ∈ S then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hind_val_mem {S : Finset (RaisePair m)} {p : RaisePair m} (hp : p ∈ S) :
        (indCfg S p : ℕ) = 1 := by simp [indCfg, hp, hM'_pos]
    have hind_val_notMem {S : Finset (RaisePair m)} {p : RaisePair m} (hp : p ∉ S) :
        (indCfg S p : ℕ) = 0 := by simp [indCfg, hp]
    have hind_inj : Function.Injective indCfg := fun S₁ S₂ h ↦ by
      ext p; have hp := congrArg Fin.val (congrFun h p)
      by_cases h1 : p ∈ S₁ <;> by_cases h2 : p ∈ S₂ <;> simp [indCfg, h1, h2] at hp ⊢
    have hvanish (f : RaiseCfg m M') (hf : f ∉ univ.image indCfg) :
        (∏ p : RaisePair m, raiseWeight (0 : R) (f p)) •
          (∏ s : Fin m, qGen R (0 : R) (raiseShift w f s)) = 0 := by
      have hex : ∃ p : RaisePair m, 2 ≤ (f p : ℕ) := by
        by_contra hall; push Not at hall; apply hf; rw [mem_image]
        refine ⟨univ.filter fun p ↦ (f p : ℕ) = 1, mem_univ _, funext fun p ↦ Fin.ext ?_⟩
        have hlt := hall p
        rcases hp : (f p : ℕ) with _ | _ | _
        · simp [indCfg, hp]
        · simp [indCfg, hp, hM'_pos]
        · omega
      rcases hex with ⟨p₀, hp₀⟩
      have hw0 : raiseWeight (0 : R) (f p₀) = 0 := by
        rw [raiseWeight_eval_zero]
        simp [show (f p₀ : ℕ) ≠ 0 by omega, show (f p₀ : ℕ) ≠ 1 by omega]
      rw [prod_eq_zero (mem_univ p₀) hw0, zero_smul]
    rw [← sum_subset (subset_univ (univ.image indCfg)) (fun f _ hf ↦ hvanish f hf),
      sum_image (fun _ _ _ _ h ↦ hind_inj h), powerset_univ]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [hΦ_mon]
    have hwt : (∏ p : RaisePair m, raiseWeight (0 : R) (indCfg S p)) = (-1 : R) ^ S.card := by
      rw [← prod_subset (subset_univ S) (fun p _ hpS ↦ by rw [hind_val_notMem hpS]; simp),
        prod_congr rfl (g := fun _ ↦ (-1 : R)) (fun p hpS ↦ by rw [hind_val_mem hpS]; simp),
        prod_const]
    have hgd : g ((∑ p ∈ S, Finsupp.single p.1.2 1) + ∑ p ∈ univ \ S, Finsupp.single p.1.1 1) =
        ∏ s : Fin m, qGen R (0 : R) (raiseShift w (indCfg S) s) := by
      refine prod_congr rfl fun s _ ↦ congrArg (qGen R 0) ?_
      have htot : (∑ p : RaisePair m, if p.1.1 = s then (1 : ℕ) else 0) = m - 1 - (s : ℕ) := by
        have hcard : (univ.filter fun p : RaisePair m ↦ p.1.1 = s).card = (Ioi s).card :=
          Finset.card_bij (fun p _ ↦ p.1.2)
            (fun p hp ↦ mem_Ioi.mpr ((mem_filter.mp hp).2 ▸ p.2))
            (fun _ hp₁ _ hp₂ h ↦ Subtype.ext (Prod.ext
              ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm) h))
            (fun j hj ↦ ⟨⟨(s, j), mem_Ioi.mp hj⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
        rw [← card_filter, hcard, Fin.card_Ioi]
      have hd1 : (∑ p ∈ S, Finsupp.single p.1.2 (1 : ℕ)) s =
          ∑ p ∈ S, if p.1.2 = s then 1 else 0 := hfs_apply S (fun p ↦ p.1.2) s
      have hd2 : (∑ p ∈ univ \ S, Finsupp.single p.1.1 (1 : ℕ)) s =
          (m - 1 - (s : ℕ)) - ∑ p ∈ S, if p.1.1 = s then 1 else 0 := by
        have hadd := sum_sdiff (s₁ := S) (s₂ := univ)
          (f := fun p : RaisePair m ↦ if p.1.1 = s then (1 : ℕ) else 0) (subset_univ S)
        rw [htot] at hadd
        have hsdiff_sum := hfs_apply (univ \ S) (fun p ↦ p.1.1) s
        omega
      have hle_tot : (∑ p ∈ S, if p.1.1 = s then (1 : ℕ) else 0) ≤ m - 1 - (s : ℕ) := by
        rw [← htot]; exact sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      rw [Finsupp.add_apply, hd1, hd2, Nat.cast_add, Nat.cast_sub hle_tot, raiseShift_def]
      have hs1 : (∑ p : RaisePair m, if p.1.1 = s then (indCfg S p : ℤ) else 0) =
          ((∑ p ∈ S, if p.1.1 = s then (1 : ℕ) else 0 : ℕ) : ℤ) := by
        rw [Nat.cast_sum, ← sum_subset (subset_univ S)
          (fun p _ hpS ↦ by rw [hind_val_notMem hpS]; simp)]
        exact sum_congr rfl fun p hpS ↦ by rw [hind_val_mem hpS]; simp
      have hs2 : (∑ p : RaisePair m, if p.1.2 = s then (indCfg S p : ℤ) else 0) =
          ((∑ p ∈ S, if p.1.2 = s then (1 : ℕ) else 0 : ℕ) : ℤ) := by
        rw [Nat.cast_sum, ← sum_subset (subset_univ S)
          (fun p _ hpS ↦ by rw [hind_val_notMem hpS]; simp)]
        exact sum_congr rfl fun p hpS ↦ by rw [hind_val_mem hpS]; simp
      rw [hs1, hs2]; ring
    rw [hgd, hwt, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← hΦ_prod, ← hprod_pair, ← alternant_staircase_eq_prod ℤ m, hΦ_alt]

/-- For a partition `μ : n.Partition`, `schurComp R (partitionToIntList μ)` equals the canonical
Schur symmetric function `DirectSum.of _ n (stableSchur R μ)`. -/
@[simp, grind =] theorem schurComp_partitionToIntList (R : Type*) [CommRing R] {n : ℕ}
    (μ : n.Partition) :
    schurComp R (partitionToIntList μ) =
      DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n (stableSchur R μ) := by
  rw [← hlQComp_eval_zero_eq_schurComp, ← hlQ_def, hlQ_eval_zero]

/-- **Dual Jacobi–Trudi identity** (`S_μ = det(e_{μ'_i - i + j})`): for any partition
`μ : n.Partition` and `r ≥ μ_1`, `schurComp R (partitionToIntList μ)` equals the determinant of
elementary generators `bGen R 0` along the conjugate parts `(ofPartition μ).colLen`. -/
theorem schurComp_partitionToIntList_eq_det_bGen (R : Type*) [CommRing R] {n : ℕ}
    (μ : n.Partition) {r : ℕ} (hr : partitionFirstPart μ ≤ r) :
    schurComp R (partitionToIntList μ) =
      (Matrix.of fun i j : Fin r ↦
        bGen R (0 : R) (((ofPartition μ).colLen i : ℤ) - (i : ℤ) + (j : ℤ))).det := by
  rw [schurComp_partitionToIntList]
  refine SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [specialization_of, coe_stableSymmetricProj_stableSchur,
    μ.schurPoly_eq_det_esymmInt (partitionFirstPart_def μ ▸ hr), AlgHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  by_cases hk : 0 ≤ ((ofPartition μ).colLen i : ℤ) - (i : ℤ) + (j : ℤ)
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk
    rw [hm, bGen_eval_zero_nat, specialization_of, coe_stableSymmetricProj_stableEsymm,
      esymmInt_natCast]
  · have hlt := not_le.mp hk
    rw [bGen_of_neg (0 : R) hlt, map_zero, esymmInt_of_neg hlt]

end SchurComposition

/-! ### 2. Partition specializations at `t = 0` and `t = -1` -/

section Specializations

/-- Duality at `t = 0`: `Q_λ(X; 0) = B_{λ'}(X; 0)` for every partition `λ : n.Partition`. -/
theorem hlQ_eval_zero_eq_hlB_conjugate (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    hlQ R (0 : R) lam = hlB R (0 : R) lam.conjugate := by
  rw [hlQ_eval_zero, hlB_eval_zero, _root_.Nat.Partition.conjugate_conjugate]

/-- Jacobi–Trudi specialization `Q_λ(X; 0) = S_λ(X)` for every partition `λ : n.Partition`. -/
theorem hlQ_eval_zero_eq_schurComp (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    hlQ R (0 : R) lam = schurComp R (partitionToIntList lam) := by
  rw [hlQ_def, hlQComp_eval_zero_eq_schurComp]

/-- Conjugate Jacobi–Trudi specialization `B_λ(X; 0) = S_{λ'}(X)` for `λ : n.Partition`. -/
theorem hlB_eval_zero_eq_schurComp_conjugate (R : Type*) [CommRing R] {n : ℕ}
    (lam : n.Partition) :
    hlB R (0 : R) lam = schurComp R (partitionToIntList lam.conjugate) := by
  rw [hlB_eval_zero, schurComp_partitionToIntList]

/-- Pfaffian specialization `Q_λ(X; -1) = Q'_λ(X)` for every partition `λ : n.Partition`. -/
@[simp, grind =] theorem hlQ_eval_neg_one (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    hlQ R (-1 : R) lam = schurQPrimeComp R (partitionToIntList lam) := by
  rw [hlQ_def, hlQComp_eval_neg_one]

/-- Dual Pfaffian specialization `B_λ(X; -1) = Q'_λ(X)` for every partition `λ : n.Partition`. -/
@[simp, grind =] theorem hlB_eval_neg_one (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    hlB R (-1 : R) lam = schurQPrimeComp R (partitionToIntList lam) := by
  rw [hlB_def, hlBComp_eval_neg_one]

/-- At `t = -1`, `Q_λ(X; -1)` and `B_λ(X; -1)` coincide for every partition `λ : n.Partition`. -/
theorem hlQ_eval_neg_one_eq_hlB_eval_neg_one (R : Type*) [CommRing R] {n : ℕ}
    (lam : n.Partition) : hlQ R (-1 : R) lam = hlB R (-1 : R) lam := by
  rw [hlQ_eval_neg_one, hlB_eval_neg_one]

/-- Single-row specialization `Q_{(n)}(X; 0) = h_n(X)`. -/
@[grind =] theorem hlQ_indiscrete_zero (R : Type*) [CommRing R] (n : ℕ) :
    hlQ R (0 : R) (_root_.Nat.Partition.indiscrete n) =
      DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n (stableHsymm R n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [hlQ_zero, stableHsymm_zero, of_stableSymmetricOne]
  · rw [hlQ_indiscrete (0 : R) hn, qGen_eval_zero_nat]

/-- Single-column specialization `Q_{(1^n)}(X; 0) = e_n(X)`. -/
@[grind =] theorem hlQ_ones_zero (R : Type*) [CommRing R] (n : ℕ) :
    hlQ R (0 : R) (TauCeti.Nat.Partition.ones n) =
      DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n (stableEsymm R n) := by
  rw [hlQ_eval_zero]; congr 1
  exact stableSymmetricProj_injective_of_le (le_rfl : n ≤ n) (Subtype.ext <| by
    rw [coe_stableSymmetricProj_stableSchur, coe_stableSymmetricProj_stableEsymm, schurPoly_ones])

/-- Dual single-column specialization `B_{(1^n)}(X; 0) = h_n(X)`. -/
@[grind =] theorem hlB_ones_zero (R : Type*) [CommRing R] (n : ℕ) :
    hlB R (0 : R) (TauCeti.Nat.Partition.ones n) =
      DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n (stableHsymm R n) := by
  rw [← omega_hlQ, hlQ_ones_zero, omega_of_stableEsymm]

/-- Dual single-row specialization `B_{(n)}(X; 0) = e_n(X)`. -/
@[grind =] theorem hlB_indiscrete_zero (R : Type*) [CommRing R] (n : ℕ) :
    hlB R (0 : R) (_root_.Nat.Partition.indiscrete n) =
      DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n (stableEsymm R n) := by
  rw [← omega_hlQ, hlQ_indiscrete_zero, omega_of_stableHsymm]

end Specializations

/-! ### 3. Monomial symmetric function expansions of `q_n` and `b_n` -/

section MonomialExpansions

private lemma coeff_powerSeries_prod_finset {σ R : Type*} [DecidableEq σ] [CommRing R]
    (w : ℕ → R) (S : Finset σ) :
    ∀ (r : ℕ) (d : σ →₀ ℕ),
      (PowerSeries.coeff r
          (∏ i ∈ S, PowerSeries.mk fun k ↦ C (w k) * (X i : MvPolynomial σ R) ^ k)).coeff d =
        if d.support ⊆ S ∧ ∑ i ∈ S, d i = r then ∏ i ∈ S, w (d i) else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro r d
    rw [prod_empty, PowerSeries.coeff_one, prod_empty, sum_empty]
    rcases r with _ | r
    · rw [ite_eq_left rfl, coeff_one]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hnot : ¬ (d.support ⊆ ∅ ∧ 0 = 0) := fun ⟨h, _⟩ ↦
          hd0 (Finsupp.support_eq_empty.mp (subset_empty.mp h))
        rw [ite_eq_right (Ne.symm hd0), ite_eq_right hnot]
    · simp
  | @insert a S ha ih =>
    intro r d
    rw [prod_insert ha, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_sum]
    have hterm (k : ℕ) :
        (PowerSeries.coeff k (PowerSeries.mk fun m ↦ C (w m) * (X a : MvPolynomial σ R) ^ m) *
            PowerSeries.coeff (r - k)
              (∏ i ∈ S, PowerSeries.mk fun m ↦ C (w m) * (X i : MvPolynomial σ R) ^ m)).coeff d =
          if Finsupp.single a k ≤ d then
            w k * (PowerSeries.coeff (r - k)
                (∏ i ∈ S, PowerSeries.mk fun m ↦
                  C (w m) * (X i : MvPolynomial σ R) ^ m)).coeff (d - Finsupp.single a k)
          else 0 := by
      rw [PowerSeries.coeff_mk, C_mul_X_pow_eq_monomial, coeff_monomial_mul']
    simp_rw [hterm, ih]
    by_cases hc : d.support ⊆ insert a S ∧ ∑ i ∈ insert a S, d i = r
    · rw [ite_eq_left hc, prod_insert ha]
      have hda_le : d a ≤ r := by have hs := hc.2; rw [sum_insert ha] at hs; omega
      rw [sum_eq_single (d a)]
      · have hle : Finsupp.single a (d a) ≤ d := fun i ↦ by
          rcases eq_or_ne i a with rfl | hia
          · simp
          · simp [hia]
        have hcondS : (d - Finsupp.single a (d a)).support ⊆ S ∧
            ∑ i ∈ S, (d - Finsupp.single a (d a)) i = r - d a := by
          refine ⟨fun i hi ↦ ?_, ?_⟩
          · have hne := Finsupp.mem_support_iff.mp hi
            have hia : i ≠ a := fun h ↦ by subst h; simp at hne
            have hid : i ∈ d.support :=
              Finsupp.mem_support_iff.mpr fun h0 ↦ hne (by simp [hia, h0])
            exact (mem_insert.mp (hc.1 hid)).resolve_left hia
          · have hsum_eq : ∑ i ∈ S, (d - Finsupp.single a (d a)) i = ∑ i ∈ S, d i :=
              sum_congr rfl fun i hiS ↦ by simp [show i ≠ a from fun h ↦ ha (h ▸ hiS)]
            have hs := hc.2; rw [sum_insert ha] at hs; rw [hsum_eq]; omega
        have hprodS : (∏ i ∈ S, w ((d - Finsupp.single a (d a)) i)) = ∏ i ∈ S, w (d i) :=
          prod_congr rfl fun i hiS ↦ by simp [show i ≠ a from fun h ↦ ha (h ▸ hiS)]
        rw [ite_eq_left hle, ite_eq_left hcondS, hprodS]
      · intro k _ hka; split_ifs with hle hcondS
        · exfalso; apply hka
          have h1 : k ≤ d a := by simpa using hle a
          have h2 : d a - k = 0 := by
            simpa using Finsupp.notMem_support_iff.mp fun hm ↦ ha (hcondS.1 hm)
          omega
        · exact mul_zero _
        · rfl
      · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hda_le)) h
    · rw [ite_eq_right hc]; refine sum_eq_zero fun k hk ↦ ?_
      split_ifs with hle hcondS
      · exfalso; apply hc
        have hka : k = d a := by
          have h1 : k ≤ d a := by simpa using hle a
          have h2 : d a - k = 0 := by
            simpa using Finsupp.notMem_support_iff.mp fun hm ↦ ha (hcondS.1 hm)
          omega
        subst hka; refine ⟨fun i hi ↦ ?_, ?_⟩
        · rcases eq_or_ne i a with rfl | hia
          · exact mem_insert_self i S
          · refine mem_insert_of_mem (hcondS.1 (Finsupp.mem_support_iff.mpr ?_))
            simpa [hia] using Finsupp.mem_support_iff.mp hi
        · rw [sum_insert ha]
          have hsum_eq : ∑ i ∈ S, d i = ∑ i ∈ S, (d - Finsupp.single a (d a)) i :=
            sum_congr rfl fun i hiS ↦ by simp [show i ≠ a from fun h ↦ ha (h ▸ hiS)]
          have hk_le : d a ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
          rw [hsum_eq, hcondS.2]; omega
      · exact mul_zero _
      · rfl

private lemma eq_of_sum_stableMsymm_of_mk_eq {R : Type*} [CommRing R] (n : ℕ)
    (F : ℕ → SymmetricFunction R) (w : ℕ → R) (hw0 : w 0 = 1) (c : n.Partition → R)
    (hF : F n = DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n (F n n))
    (hps : PowerSeries.mk (fun r ↦ SymmetricFunction.specialization R n (F r)) =
      ∏ i : Fin n, PowerSeries.mk fun k ↦ C (w k) * (X i : MvPolynomial (Fin n) R) ^ k)
    (hc : ∀ (d : Fin n →₀ ℕ) (hd : d.degree = n),
      ∏ i ∈ d.support, w (d i) = c (weightPartition d hd)) :
    F n = DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n
      (∑ lam : n.Partition, c lam • stableMsymm R lam) := by
  rw [hF]; congr 1
  refine stableSymmetricProj_injective_of_le (le_rfl : n ≤ n) (Subtype.ext ?_)
  rw [map_sum, Submodule.coe_sum, show
    (stableSymmetricProj R n n (F n n) : MvPolynomial (Fin n) R) =
      SymmetricFunction.specialization R n (F n) by rw [← specialization_of, ← hF]]
  ext d
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) R ↦ p.coeff d)
    (congrArg (PowerSeries.coeff n) hps)
  simp only [PowerSeries.coeff_mk] at hcoeff
  rw [hcoeff, coeff_powerSeries_prod_finset w univ n d, coeff_sum]
  by_cases hd : d.degree = n
  · have hcond : d.support ⊆ univ ∧ ∑ i : Fin n, d i = n :=
      ⟨d.support.subset_univ, by rwa [← Finsupp.degree_eq_sum]⟩
    rw [ite_eq_left hcond, sum_eq_single (weightPartition d hd)]
    · rw [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableMsymm, coeff_smul,
        coeff_msymm R _ hd, ite_eq_left rfl, smul_eq_mul, mul_one,
        ← prod_subset d.support.subset_univ fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.mp hi, hw0], hc d hd]
    · intro lam _ hne
      simp [coe_stableSymmetricProj_stableMsymm, coeff_msymm R lam hd, hne.symm]
    · intro h; exact absurd (mem_univ _) h
  · have hncond : ¬ (d.support ⊆ univ ∧ ∑ i : Fin n, d i = n) :=
      fun ⟨_, hs⟩ ↦ hd (by rwa [Finsupp.degree_eq_sum])
    rw [ite_eq_right hncond]
    refine (sum_eq_zero fun lam _ ↦ ?_).symm
    simp [coe_stableSymmetricProj_stableMsymm, coeff_msymm_eq_zero_of_degree_ne R lam hd]

/-- **Monomial expansion of `q_n`**: `q_n(X; t) = ∑_{|λ| = n} (1 - t)^{ℓ(λ)} m_λ` over every
commutative ring `R`. -/
theorem qGen_eq_sum_stableMsymm (R : Type*) [CommRing R] (t : R) (n : ℕ) :
    qGen R t (n : ℤ) =
      DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n
        (∑ lam : n.Partition, (1 - t) ^ lam.parts.card • stableMsymm R lam) := by
  let w : ℕ → R := fun k ↦ if k = 0 then 1 else 1 - t
  refine eq_of_sum_stableMsymm_of_mk_eq n (fun r ↦ qGen R t r) w rfl
    (fun lam ↦ (1 - t) ^ lam.parts.card) (qGen_eq_of t n) ?_ fun d hd ↦ ?_
  · have hes : PowerSeries.mk (fun k ↦ C ((-t) ^ k) * esymm (Fin n) R k) =
        ∏ i : Fin n, (1 - PowerSeries.C (C t * X i : MvPolynomial (Fin n) R) * PowerSeries.X) := by
      have h := congrArg (PowerSeries.rescale (-C t : MvPolynomial (Fin n) R))
        (mk_esymm_eq_prod_one_add_X (σ := Fin n) R)
      rw [PowerSeries.rescale_mk, map_prod] at h
      refine (PowerSeries.ext fun k ↦ by simp [PowerSeries.coeff_mk]).trans (h.trans ?_)
      refine prod_congr rfl fun i _ ↦ PowerSeries.ext fun k ↦ ?_
      rw [PowerSeries.coeff_rescale, map_add, map_sub, PowerSeries.coeff_one,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      rcases k with _ | _ | k <;> [simp; simp; skip]
      rw [ite_eq_right (by omega : k + 2 ≠ 0), ite_eq_right (by omega : k + 2 ≠ 1)]; ring
    have hq_ps : PowerSeries.mk (fun r ↦ SymmetricFunction.specialization R n (qGen R t (r : ℤ))) =
        (∏ i : Fin n, PowerSeries.mk fun m ↦ (X i : MvPolynomial (Fin n) R) ^ m) *
          ∏ i : Fin n,
            (1 - PowerSeries.C (C t * X i : MvPolynomial (Fin n) R) * PowerSeries.X) := by
      rw [← mk_hsymm_eq_prod_mk_pow (σ := Fin n) R, ← hes, mul_comm]
      refine PowerSeries.ext fun r ↦ ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, qGen_natCast, map_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_mul, specialization_of, specialization_of,
        coe_stableSymmetricProj_stableHsymm, coe_stableSymmetricProj_stableEsymm,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      ring
    rw [hq_ps, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ PowerSeries.ext fun k ↦ ?_
    rcases k with _ | k
    · simp [w]
    · rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        ← mul_assoc, mul_comm _ (PowerSeries.C _), PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      simp only [w, Nat.succ_ne_zero, ↓reduceIte, map_sub, map_one, pow_succ']; ring
  · rw [weightPartition_parts, Multiset.card_map, Finset.card_val,
      prod_congr rfl (g := fun _ ↦ 1 - t) fun i hi ↦ by simp [w, Finsupp.mem_support_iff.mp hi],
      prod_const]

/-- **Monomial expansion of `b_n`**:
`b_n(X; t) = ∑_{|λ| = n} (-t)^{n - ℓ(λ)} (1 - t)^{ℓ(λ)} m_λ` over every commutative ring `R`. -/
theorem bGen_eq_sum_stableMsymm (R : Type*) [CommRing R] (t : R) (n : ℕ) :
    bGen R t (n : ℤ) =
      DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n
        (∑ lam : n.Partition,
          ((-t) ^ (n - lam.parts.card) * (1 - t) ^ lam.parts.card) • stableMsymm R lam) := by
  let w : ℕ → R := fun k ↦ if k = 0 then 1 else (1 - t) * (-t) ^ (k - 1)
  refine eq_of_sum_stableMsymm_of_mk_eq n (fun r ↦ bGen R t r) w rfl
    (fun lam ↦ (-t) ^ (n - lam.parts.card) * (1 - t) ^ lam.parts.card) (bGen_eq_of t n)
    ?_ fun d hd ↦ ?_
  · have hhs : PowerSeries.mk (fun k ↦ C ((-t) ^ k) * hsymm (Fin n) R k) =
        ∏ i : Fin n, PowerSeries.mk fun m ↦ (-C t * X i : MvPolynomial (Fin n) R) ^ m := by
      have h := congrArg (PowerSeries.rescale (-C t : MvPolynomial (Fin n) R))
        (mk_hsymm_eq_prod_mk_pow (σ := Fin n) R)
      rw [PowerSeries.rescale_mk, map_prod] at h
      refine (PowerSeries.ext fun k ↦ by simp [PowerSeries.coeff_mk]).trans (h.trans ?_)
      refine prod_congr rfl fun i _ ↦ PowerSeries.ext fun m ↦ ?_
      rw [PowerSeries.rescale_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_pow]
    have hb_ps : PowerSeries.mk (fun r ↦ SymmetricFunction.specialization R n (bGen R t (r : ℤ))) =
        (∏ i : Fin n, (1 + PowerSeries.C (X i : MvPolynomial (Fin n) R) * PowerSeries.X)) *
          ∏ i : Fin n, PowerSeries.mk fun m ↦ (-C t * X i : MvPolynomial (Fin n) R) ^ m := by
      rw [← mk_esymm_eq_prod_one_add_X (σ := Fin n) R, ← hhs, mul_comm]
      refine PowerSeries.ext fun r ↦ ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, bGen_natCast, map_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_mul, specialization_of, specialization_of,
        coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stableHsymm,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      ring
    rw [hb_ps, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ PowerSeries.ext fun k ↦ ?_
    rcases k with _ | k
    · simp [w]
    · rw [add_mul, one_mul, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        mul_assoc (PowerSeries.C _), mul_comm PowerSeries.X _, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]
      simp only [w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_pow, pow_succ',
        map_mul, map_sub, map_one, map_pow, map_neg]
      ring
  · rw [weightPartition_parts, Multiset.card_map, Finset.card_val,
      prod_congr rfl (g := fun i ↦ (1 - t) * (-t) ^ (d i - 1)) fun i hi ↦ by
        simp [w, Finsupp.mem_support_iff.mp hi],
      prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]
    have h1 : (∑ i ∈ d.support, (d i - 1)) + d.support.card = ∑ i ∈ d.support, d i := by
      rw [Finset.card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun i hi ↦
        Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have h2 : ∑ i ∈ d.support, d i = n := by
      refine (sum_subset d.support.subset_univ fun i _ hi ↦
        Finsupp.notMem_support_iff.mp hi).trans ?_
      rwa [← Finsupp.degree_eq_sum]
    rw [show ∑ i ∈ d.support, (d i - 1) = n - d.support.card by omega, mul_comm]

/-- Integer-indexed monomial expansion of `q_m` for all `m ∈ ℤ` (`0` for `m < 0`). -/
theorem qGen_int_eq_sum_stableMsymm (R : Type*) [CommRing R] (t : R) (m : ℤ) :
    qGen R t m =
      if 0 ≤ m then
        DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) m.toNat
          (∑ lam : m.toNat.Partition, (1 - t) ^ lam.parts.card • stableMsymm R lam)
      else 0 := by
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm; simp [qGen_eq_sum_stableMsymm]
  · simp [qGen_of_neg t (not_le.mp hm), hm]

/-- Integer-indexed monomial expansion of `b_m` for all `m ∈ ℤ` (`0` for `m < 0`). -/
theorem bGen_int_eq_sum_stableMsymm (R : Type*) [CommRing R] (t : R) (m : ℤ) :
    bGen R t m =
      if 0 ≤ m then
        DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) m.toNat
          (∑ lam : m.toNat.Partition,
            ((-t) ^ (m.toNat - lam.parts.card) * (1 - t) ^ lam.parts.card) • stableMsymm R lam)
      else 0 := by
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm; simp [bGen_eq_sum_stableMsymm]
  · simp [bGen_of_neg t (not_le.mp hm), hm]

end MonomialExpansions

/-! ### 4. Commuting square and degree-`2` inequivalence `Q_{λ'} ≠ B_λ` at `λ = (2)` -/

section CommutingSquareAndDegreeTwo

/-- Commuting square of `ω` and `t = 0` specialization: `ω` exchanges `Q_λ` with `B_λ`, `t = 0`
specializes `Q_λ ↦ S_λ` and `B_λ ↦ S_{λ'}`, and `ω(S_λ) = S_{λ'}`. -/
theorem hlQ_hlB_schur_comm_diagram (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    SymmetricFunction.omega R (hlQ R (0 : R) lam) = hlB R (0 : R) lam ∧
      hlQ R (0 : R) lam =
        DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n (stableSchur R lam) ∧
      hlB R (0 : R) lam =
        DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n (stableSchur R lam.conjugate) ∧
      SymmetricFunction.omega R
          (DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n (stableSchur R lam)) =
        DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) n (stableSchur R lam.conjugate) :=
  ⟨omega_hlQ (0 : R) lam, hlQ_eval_zero R lam, hlB_eval_zero R lam, omega_of_stableSchur lam⟩

private lemma stableHsymm_one_mul_stableEsymm_one (R : Type*) [CommRing R] :
    (DirectSum.of _ 1 (stableHsymm R 1) : SymmetricFunction R) *
      DirectSum.of _ 1 (stableEsymm R 1) =
    DirectSum.of _ 2 (stableHsymm R 2) + DirectSum.of _ 2 (stableEsymm R 2) := by
  have hconv := sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R 2
  rw [ite_eq_right (by decide : 2 ≠ 0), sum_range_succ, sum_range_succ, sum_range_one,
    show 2 - 0 = 2 from rfl, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl] at hconv
  simp only [neg_one_sq, one_mul, stableHsymm_zero, of_stableSymmetricOne, pow_one, neg_one_mul,
    pow_zero, stableEsymm_zero, mul_one] at hconv
  linear_combination -hconv

/-- Explicit expansion `Q_{(2)}(X; t) = (1 - t) h_2 + (t^2 - t) e_2`. -/
theorem hlQ_indiscrete_two (R : Type*) [CommRing R] (t : R) :
    hlQ R t (_root_.Nat.Partition.indiscrete 2) =
      (1 - t) • DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) 2 (stableHsymm R 2) +
        (t ^ 2 - t) • DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) 2 (stableEsymm R 2) := by
  rw [hlQ_indiscrete t (by decide : 2 ≠ 0), qGen_natCast, sum_range_succ, sum_range_succ,
    sum_range_one, show 2 - 0 = 2 from rfl, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl]
  simp only [pow_zero, one_smul, stableEsymm_zero, of_stableSymmetricOne, mul_one,
    pow_one, stableHsymm_zero, one_mul, neg_sq, stableHsymm_one_mul_stableEsymm_one]
  simp only [Algebra.smul_def, map_sub, map_pow, map_neg, map_one]; ring

/-- Explicit expansion `B_{(2)}(X; t) = (1 - t) e_2 + (t^2 - t) h_2`. -/
theorem hlB_indiscrete_two (R : Type*) [CommRing R] (t : R) :
    hlB R t (_root_.Nat.Partition.indiscrete 2) =
      (1 - t) • DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) 2 (stableEsymm R 2) +
        (t ^ 2 - t) • DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) 2 (stableHsymm R 2) := by
  rw [← omega_hlQ, hlQ_indiscrete_two, map_add, map_smul, map_smul, omega_of_stableHsymm,
    omega_of_stableEsymm]

/-- Explicit expansion `Q_{(1^2)}(X; t) = (t^3 - t^2 - t + 1) e_2`. -/
theorem hlQ_ones_two (R : Type*) [CommRing R] (t : R) :
    hlQ R t (TauCeti.Nat.Partition.ones 2) =
      (t ^ 3 - t ^ 2 - t + 1) •
        DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) 2 (stableEsymm R 2) := by
  have hlist : partitionToIntList (TauCeti.Nat.Partition.ones 2) = [1, 1] := by
    rw [partitionToIntList_def]
    set l := (TauCeti.Nat.Partition.ones 2).parts.sort (· ≥ ·)
    have hlen : l.length = 2 := by simp [l]
    have hall : ∀ x ∈ l, x = 1 := fun x hx ↦ by
      rw [Multiset.mem_sort, TauCeti.Nat.Partition.ones_parts] at hx
      exact Multiset.eq_of_mem_replicate hx
    rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · cases hlen
    · cases hlen
    · rw [hall a (by simp), hall b (by simp)]; rfl
    · cases hlen
  rw [hlQ_def, hlist, hlQComp_def]
  have hrb : raiseBound [1, 1] = 2 := by rw [raiseBound_def]; decide
  let p₀ : RaisePair 2 := ⟨(0, 1), by decide⟩
  have hp_uniq : Unique (RaisePair 2) :=
    { default := p₀
      uniq := fun ⟨⟨i, j⟩, hij⟩ ↦ by
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide) }
  let eCfg : Fin 3 ≃ RaiseCfg 2 (raiseBound [1, 1]) :=
    { toFun := fun k _ ↦ Fin.cast (by rw [hrb]) k
      invFun := fun f ↦ Fin.cast (by rw [hrb]) (f p₀)
      left_inv := fun _ ↦ by simp
      right_inv := fun f ↦ funext fun p ↦ by rw [Subsingleton.elim p p₀]; simp }
  change ∑ f : RaiseCfg 2 (raiseBound [1, 1]),
    (∏ p : RaisePair 2, raiseWeight t (f p)) •
      ∏ s : Fin 2, qGen R t (raiseShift (fun s : Fin 2 ↦ ([1, 1] : List ℤ).get s) f s) = _
  rw [← Equiv.sum_comp eCfg, Fin.sum_univ_three]
  have hprod_p (k : Fin 3) :
      (∏ p : RaisePair 2, raiseWeight t (eCfg k p)) = raiseWeight t (k : ℕ) := by
    rw [Fintype.prod_unique]; rfl
  have hsh0 (k : Fin 3) :
      raiseShift (fun s : Fin 2 ↦ ([1, 1] : List ℤ).get s) (eCfg k) 0 = 1 + (k : ℤ) := by
    rw [raiseShift_def, Fintype.sum_unique, Fintype.sum_unique, Subsingleton.elim default p₀]
    simp [p₀, eCfg]
  have hsh1 (k : Fin 3) :
      raiseShift (fun s : Fin 2 ↦ ([1, 1] : List ℤ).get s) (eCfg k) 1 = 1 - (k : ℤ) := by
    rw [raiseShift_def, Fintype.sum_unique, Fintype.sum_unique, Subsingleton.elim default p₀]
    simp [p₀, eCfg]
  simp only [hprod_p, Fin.prod_univ_two, hsh0, hsh1, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hqneg : qGen R t ((1 : ℤ) - (2 : ℕ)) = 0 := qGen_of_neg t (by decide)
  have h11 : (DirectSum.of _ 1 (stableHsymm R 1) : SymmetricFunction R) *
      DirectSum.of _ 1 (stableHsymm R 1) =
        DirectSum.of _ 2 (stableHsymm R 2) + DirectSum.of _ 2 (stableEsymm R 2) := by
    have he1 : stableHsymm R 1 = stableEsymm R 1 :=
      stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)
    nth_rw 2 [he1]; exact stableHsymm_one_mul_stableEsymm_one R
  have hq2 : qGen R t 2 = (1 - t) • DirectSum.of _ 2 (stableHsymm R 2) +
      (t ^ 2 - t) • DirectSum.of _ 2 (stableEsymm R 2) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← hlQ_indiscrete t (by decide : 2 ≠ 0),
      hlQ_indiscrete_two]
  rw [hqneg, mul_zero, smul_zero, add_zero]
  simp only [Nat.cast_zero, add_zero, sub_zero, Nat.cast_one, sub_self, qGen_zero, mul_one,
    raiseWeight_zero, one_smul, show (1 : ℤ) + 1 = 2 from rfl, raiseWeight_succ, pow_zero,
    qGen_one, smul_mul_smul_comm, h11, hq2]
  simp only [Algebra.smul_def, map_sub, map_add, map_mul, map_pow, map_one]; ring

/-- Explicit expansion `B_{(1^2)}(X; t) = (t^3 - t^2 - t + 1) h_2`. -/
theorem hlB_ones_two (R : Type*) [CommRing R] (t : R) :
    hlB R t (TauCeti.Nat.Partition.ones 2) =
      (t ^ 3 - t ^ 2 - t + 1) •
        DirectSum.of (fun i ↦ stableSymmetricSubmodule R i) 2 (stableHsymm R 2) := by
  rw [← omega_hlQ, hlQ_ones_two, map_smul, omega_of_stableEsymm]

private lemma esymm_fin_two_two (R : Type*) [CommRing R] :
    esymm (Fin 2) R 2 = X 0 * X 1 := by
  rw [esymm]
  have hcard : powersetCard 2 (univ : Finset (Fin 2)) = {univ} := by
    ext s; simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
    exact ⟨fun hs ↦ eq_of_subset_of_card_le (subset_univ s) (by simp [hs]), fun hs ↦ by simp [hs]⟩
  rw [hcard, sum_singleton, Fin.prod_univ_two]

private lemma hsymm_fin_two_two (R : Type*) [CommRing R] :
    hsymm (Fin 2) R 2 = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 := by
  have hconv := sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin 2) R 2
  rw [ite_eq_right (by decide : 2 ≠ 0), sum_range_succ, sum_range_succ, sum_range_one,
    show 2 - 0 = 2 from rfl, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl] at hconv
  have he1 : esymm (Fin 2) R 1 = X 0 + X 1 := by simp [esymm_one, Fin.sum_univ_two]
  have hh1 : hsymm (Fin 2) R 1 = X 0 + X 1 := by
    have hc1 := sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin 2) R 1
    rw [ite_eq_right (by decide : 1 ≠ 0), sum_range_succ, sum_range_one,
      show 1 - 0 = 1 from rfl, show 1 - 1 = 0 from rfl] at hc1
    simp only [hsymm_zero, one_mul, pow_one, neg_one_mul, he1, pow_zero, esymm_zero,
      mul_one] at hc1
    linear_combination hc1
  simp only [hsymm_zero, one_mul, neg_one_sq, esymm_fin_two_two, pow_one, neg_one_mul, he1, hh1,
    pow_zero, esymm_zero, mul_one] at hconv
  linear_combination hconv

/-- Two-variable specialization `Q_{(1^2)}(x_1, x_2; t) = (t^3 - t^2 - t + 1) x_1 x_2`. -/
theorem specialization_two_hlQ_ones_two (R : Type*) [CommRing R] (t : R) :
    SymmetricFunction.specialization R 2 (hlQ R t (TauCeti.Nat.Partition.ones 2)) =
      C (t ^ 3 - t ^ 2 - t + 1) * X 0 * X 1 := by
  rw [hlQ_ones_two, map_smul, specialization_of, coe_stableSymmetricProj_stableEsymm,
    esymm_fin_two_two, Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc]

/-- Two-variable specialization
`B_{(2)}(x_1, x_2; t) = (t^2 - t) x_1^2 + (t^2 - 2 t + 1) x_1 x_2 + (t^2 - t) x_2^2`. -/
theorem specialization_two_hlB_indiscrete_two (R : Type*) [CommRing R] (t : R) :
    SymmetricFunction.specialization R 2 (hlB R t (_root_.Nat.Partition.indiscrete 2)) =
      C (t ^ 2 - t) * X 0 ^ 2 + C (t ^ 2 - 2 * t + 1) * X 0 * X 1 + C (t ^ 2 - t) * X 1 ^ 2 := by
  rw [hlB_indiscrete_two, map_add, map_smul, map_smul, specialization_of, specialization_of,
    coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stableHsymm,
    esymm_fin_two_two, hsymm_fin_two_two, Algebra.smul_def, Algebra.smul_def,
    MvPolynomial.algebraMap_eq]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]; ring

/-- Two-variable specialization
`Q_{(2)}(x_1, x_2; t) = (-t + 1) x_1^2 + (t^2 - 2 t + 1) x_1 x_2 + (-t + 1) x_2^2`. -/
theorem specialization_two_hlQ_indiscrete_two (R : Type*) [CommRing R] (t : R) :
    SymmetricFunction.specialization R 2 (hlQ R t (_root_.Nat.Partition.indiscrete 2)) =
      C (-t + 1) * X 0 ^ 2 + C (t ^ 2 - 2 * t + 1) * X 0 * X 1 + C (-t + 1) * X 1 ^ 2 := by
  rw [hlQ_indiscrete_two, map_add, map_smul, map_smul, specialization_of, specialization_of,
    coe_stableSymmetricProj_stableHsymm, coe_stableSymmetricProj_stableEsymm,
    hsymm_fin_two_two, esymm_fin_two_two, Algebra.smul_def, Algebra.smul_def,
    MvPolynomial.algebraMap_eq]
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring

/-- Two-variable specialization
`B_{(1^2)}(x_1, x_2; t) = (t^3 - t^2 - t + 1) (x_1^2 + x_1 x_2 + x_2^2)`. -/
theorem specialization_two_hlB_ones_two (R : Type*) [CommRing R] (t : R) :
    SymmetricFunction.specialization R 2 (hlB R t (TauCeti.Nat.Partition.ones 2)) =
      C (t ^ 3 - t ^ 2 - t + 1) * X 0 ^ 2 + C (t ^ 3 - t ^ 2 - t + 1) * X 0 * X 1 +
        C (t ^ 3 - t ^ 2 - t + 1) * X 1 ^ 2 := by
  rw [hlB_ones_two, map_smul, specialization_of, coe_stableSymmetricProj_stableHsymm,
    hsymm_fin_two_two, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  ring

/-- The conjugate of the single-row partition `(2)` is `(1^2)`. -/
theorem conjugate_indiscrete_two :
    (_root_.Nat.Partition.indiscrete 2).conjugate = TauCeti.Nat.Partition.ones 2 := by
  have h1 : DirectSum.of (fun i ↦ stableSymmetricSubmodule ℤ i) 2
      (stableSchur ℤ (_root_.Nat.Partition.indiscrete 2).conjugate) =
      DirectSum.of (fun i ↦ stableSymmetricSubmodule ℤ i) 2
        (stableSchur ℤ (TauCeti.Nat.Partition.ones 2)) := by
    rw [← hlB_eval_zero, hlB_indiscrete_zero, ← hlQ_ones_zero, hlQ_eval_zero]
  exact (stableSchurBasis ℤ 2).injective (by simpa using DirectSum.of_injective (i := 2) h1)

/-- Inequivalence `Q_{(1^2)}(x_1, x_2; t) ≠ B_{(2)}(x_1, x_2; t)` whenever `t^2 - t ≠ 0`. -/
theorem specialization_two_hlQ_ones_two_ne_hlB_indiscrete_two {R : Type*} [CommRing R] {t : R}
    (ht : t ^ 2 - t ≠ 0) :
    SymmetricFunction.specialization R 2 (hlQ R t (TauCeti.Nat.Partition.ones 2)) ≠
      SymmetricFunction.specialization R 2 (hlB R t (_root_.Nat.Partition.indiscrete 2)) := by
  intro heq
  have hev := congrArg (aeval ![(1 : R), 0]) heq
  rw [specialization_two_hlQ_ones_two, specialization_two_hlB_indiscrete_two] at hev
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hev
  exact ht (by linear_combination -hev)

/-- Two-variable polynomial inequivalence `Q_{λ'}(x_1, x_2; t) ≠ B_λ(x_1, x_2; t)` at `λ = (2)`
over `ℚ[t]`. -/
theorem specialization_two_hlQ_ones_two_ne_hlB_indiscrete_two_poly :
    SymmetricFunction.specialization ℚ[X] 2
        (hlQ ℚ[X] Polynomial.X (TauCeti.Nat.Partition.ones 2)) ≠
      SymmetricFunction.specialization ℚ[X] 2
        (hlB ℚ[X] Polynomial.X (_root_.Nat.Partition.indiscrete 2)) :=
  specialization_two_hlQ_ones_two_ne_hlB_indiscrete_two fun h ↦ by
    have hev := congrArg (Polynomial.eval (2 : ℚ)) h; norm_num at hev

/-- Symmetric-function inequivalence `Q_{λ'} ≠ B_λ` in `Λ(t) = SymmetricFunction HlRatFunc` at
`λ = (2)`. -/
theorem hlQ_conjugate_indiscrete_two_ne_hlB_indiscrete_two :
    hlQ HlRatFunc tVar (_root_.Nat.Partition.indiscrete 2).conjugate ≠
      hlB HlRatFunc tVar (_root_.Nat.Partition.indiscrete 2) := by
  rw [conjugate_indiscrete_two]; intro heq
  refine specialization_two_hlQ_ones_two_ne_hlB_indiscrete_two ?_
    (congrArg (SymmetricFunction.specialization HlRatFunc 2) heq)
  rw [tVar_def, ← RatFunc.algebraMap_X]; intro h0
  have hp : (Polynomial.X ^ 2 - Polynomial.X : ℚ[X]) = 0 :=
    (RatFunc.algebraMap_injective ℚ) (by simpa [map_sub, map_pow] using h0)
  have hev := congrArg (Polynomial.eval (2 : ℚ)) hp; norm_num at hev

end CommutingSquareAndDegreeTwo

end Papers.arxiv_2511_01114
