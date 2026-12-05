module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22633.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_22633.ZariskiEucl

/-!
# Dense `GL`-Orbits for General `2 × b × c` Matrix Pencils (`b ≠ c`)

This module formalizes Lemma 3.2 of `arXiv:2503.22633` for arbitrary `b ≠ c`
(`lemma_matrix_pencils`): there exists `S : Tensor3 2 b c` with dense `GL`-orbit.
-/

public section

namespace Papers.arxiv_2503_22633

open Filter Metric Topology
open scoped Matrix

private theorem mvPolynomial_eq_zero_of_eval_ball {D : ℕ} (x₀ : Fin D → ℂ) {r : ℝ} (hr : 0 < r)
    (P : MvPolynomial (Fin D) ℂ)
    (hP : ∀ x ∈ Metric.ball x₀ r, MvPolynomial.eval x P = 0) : P = 0 := by
  induction D generalizing r with
  | zero =>
    have h0 := hP x₀ (Metric.mem_ball_self hr)
    have hev : ∀ Q : MvPolynomial (Fin 0) ℂ,
        (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)) Q = MvPolynomial.eval x₀ Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p i => exact Fin.elim0 i
    exact (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).injective (by simp [hev P, h0])
  | succ n ih =>
    let e := MvPolynomial.finSuccEquiv ℂ n
    suffices hcoeff : ∀ k : ℕ, (e P).coeff k = 0 from
      e.injective (by
        rw [map_zero]
        exact AddMonoidAlgebra.ext (Finsupp.ext fun k => (hcoeff k).trans
          (Polynomial.coeff_zero k).symm))
    intro k
    refine ih (Fin.tail x₀) hr ((e P).coeff k) fun y hy => ?_
    let evy : MvPolynomial (Fin n) ℂ →+* ℂ := MvPolynomial.eval y
    have hball : ∀ t ∈ Metric.ball (x₀ 0) r,
        ((e P).map evy).eval t = 0 := by
      intro t ht
      let x : Fin (n + 1) → ℂ := Fin.cons t y
      have hx : x ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_pi_lt_iff hr] at hy ⊢
        refine Fin.cases ?_ (fun i => ?_)
        · exact ht
        · simpa [x, Fin.tail] using hy i
      have hev := hP x hx
      have heval_eq : ∀ Q : MvPolynomial (Fin (n + 1)) ℂ,
          Polynomial.eval t (Polynomial.map evy (e Q)) = MvPolynomial.eval x Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C a =>
          dsimp only [e]
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
            IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ),
            Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
            Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_C,
            MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]
          congr 1
          refine Fin.cases ?_ (fun j => ?_) i
          · dsimp only [e]
            rw [MvPolynomial.finSuccEquiv_X_zero]
            simp [x]
          · dsimp only [e]
            rw [MvPolynomial.finSuccEquiv_X_succ]
            simp [x, evy]
      rw [heval_eq P, hev]
    have hpoly0 : (e P).map evy = 0 := by
      by_contra hnz
      have hball_inf : (Metric.ball (x₀ 0) r).Infinite := by
        let f : ℕ → ℂ := fun m => x₀ 0 + (((r / 2) / ((m : ℝ) + 1) : ℝ) : ℂ)
        have hf_inj : Function.Injective f := fun a b h => by
          have h1 : (((r / 2) / ((a : ℝ) + 1) : ℝ) : ℂ) =
              (((r / 2) / ((b : ℝ) + 1) : ℝ) : ℂ) := add_left_cancel h
          have ha_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
          have hb_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
          have hmul := (div_eq_div_iff ha_pos.ne' hb_pos.ne').mp (Complex.ofReal_injective h1)
          have hlt := half_pos hr
          have hdiff : (r / 2) * ((b : ℝ) - (a : ℝ)) = 0 := by linarith
          have hba : (b : ℝ) - (a : ℝ) = 0 := (mul_eq_zero.mp hdiff).resolve_left hlt.ne'
          exact Nat.cast_injective (R := ℝ) (by linarith)
        refine (Set.infinite_range_of_injective hf_inj).mono ?_
        rintro _ ⟨m, rfl⟩
        dsimp only [f]
        rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact (div_le_self (le_of_lt (half_pos hr))
          (by linarith [Nat.cast_nonneg (α := ℝ) m])).trans_lt (half_lt_self hr)
      have hsub : Metric.ball (x₀ 0) r ⊆ ↑(((e P).map evy).roots.toFinset) :=
        fun t ht => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hnz).mpr (hball t ht))
      exact hball_inf (((e P).map evy).roots.toFinset.finite_toSet.subset hsub)
    have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff k) hpoly0
    simpa [evy, Polynomial.coeff_map] using hcoeff

private theorem dense_of_ball_subset_glOrbit3 {a b c : ℕ} (S T₀ : Tensor3 a b c)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball T₀ r ⊆ glOrbit3 S) :
    Dense (glOrbit3 S) := by
  let eN : (Fin a × Fin a) ⊕ (Fin b × Fin b) ⊕ (Fin c × Fin c) ≃
      Fin (a * a + b * b + c * c) :=
    (finProdFinEquiv.sumCongr
      ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv
      |>.trans (finCongr (by ring))
  let eD : (Fin a × Fin b × Fin c) ≃ Fin (a * b * c) :=
    (Equiv.prodAssoc _ _ _ |>.symm.trans (finProdFinEquiv.prodCongr (Equiv.refl _))).trans
      finProdFinEquiv |>.trans (finCongr (by ring))
  let N := a * a + b * b + c * c
  let D := a * b * c
  let qA : MvPolynomial (Fin N) ℂ :=
    Matrix.det (Matrix.of fun i j : Fin a => MvPolynomial.X (eN (Sum.inl (i, j))))
  let qB : MvPolynomial (Fin N) ℂ :=
    Matrix.det (Matrix.of fun i j : Fin b => MvPolynomial.X (eN (Sum.inr (Sum.inl (i, j)))))
  let qC : MvPolynomial (Fin N) ℂ :=
    Matrix.det (Matrix.of fun i j : Fin c => MvPolynomial.X (eN (Sum.inr (Sum.inr (i, j)))))
  let q : MvPolynomial (Fin N) ℂ := qA * qB * qC
  let z1 : Fin N → ℂ := fun n => match eN.symm n with
    | Sum.inl (i, j) => if i = j then 1 else 0
    | Sum.inr (Sum.inl (i, j)) => if i = j then 1 else 0
    | Sum.inr (Sum.inr (i, j)) => if i = j then 1 else 0
  have hq_ne : q ≠ 0 := by
    intro h0
    have hev : MvPolynomial.eval z1 q = 0 := by rw [h0, map_zero]
    have h1 : MvPolynomial.eval z1 q = 1 := by
      simp only [q, qA, qB, qC, map_mul, RingHom.map_det]
      have hd1 : ((MvPolynomial.eval z1).mapMatrix
          (Matrix.of fun i j : Fin a => MvPolynomial.X (eN (Sum.inl (i, j))))).det = 1 := by
        have hM : ((MvPolynomial.eval z1).mapMatrix
            (Matrix.of fun i j : Fin a => MvPolynomial.X (eN (Sum.inl (i, j))))) = 1 := by
          ext i j; simp [z1, Matrix.one_apply]
        rw [hM, Matrix.det_one]
      have hd2 : ((MvPolynomial.eval z1).mapMatrix
          (Matrix.of fun i j : Fin b =>
            MvPolynomial.X (eN (Sum.inr (Sum.inl (i, j)))))).det = 1 := by
        have hM : ((MvPolynomial.eval z1).mapMatrix
            (Matrix.of fun i j : Fin b =>
              MvPolynomial.X (eN (Sum.inr (Sum.inl (i, j)))))) = 1 := by
          ext i j; simp [z1, Matrix.one_apply]
        rw [hM, Matrix.det_one]
      have hd3 : ((MvPolynomial.eval z1).mapMatrix
          (Matrix.of fun i j : Fin c =>
            MvPolynomial.X (eN (Sum.inr (Sum.inr (i, j)))))).det = 1 := by
        have hM : ((MvPolynomial.eval z1).mapMatrix
            (Matrix.of fun i j : Fin c =>
              MvPolynomial.X (eN (Sum.inr (Sum.inr (i, j)))))) = 1 := by
          ext i j; simp [z1, Matrix.one_apply]
        rw [hM, Matrix.det_one]
      rw [hd1, hd2, hd3, mul_one, mul_one]
    rw [h1] at hev; exact one_ne_zero hev
  let Φ : Fin D → MvPolynomial (Fin N) ℂ := fun d =>
    let p := eD.symm d
    ∑ i' : Fin a, ∑ j' : Fin b, ∑ k' : Fin c,
      MvPolynomial.X (eN (Sum.inl (p.1, i'))) *
      MvPolynomial.X (eN (Sum.inr (Sum.inl (p.2.1, j')))) *
      MvPolynomial.X (eN (Sum.inr (Sum.inr (p.2.2, k')))) *
      MvPolynomial.C (S i' j' k')
  let toVec : Tensor3 a b c → (Fin D → ℂ) := fun X d =>
    let p := eD.symm d; X p.1 p.2.1 p.2.2
  let ofVec : (Fin D → ℂ) → Tensor3 a b c := fun v i j k => v (eD (i, j, k))
  have hofVec_cont : Continuous ofVec := by
    refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
    exact continuous_apply (eD (i, j, k))
  have hofVec_toVec : ∀ X : Tensor3 a b c, ofVec (toVec X) = X := fun X => by
    ext i j k; simp [ofVec, toVec]
  have him_sub : {x : Fin D → ℂ | ∃ z : Fin N → ℂ, MvPolynomial.eval z q ≠ 0 ∧
      x = fun d => MvPolynomial.eval z (Φ d)} ⊆ toVec '' glOrbit3 S := by
    rintro x ⟨z, hz, rfl⟩
    let A : Matrix (Fin a) (Fin a) ℂ := Matrix.of fun i j => z (eN (Sum.inl (i, j)))
    let B : Matrix (Fin b) (Fin b) ℂ := Matrix.of fun i j => z (eN (Sum.inr (Sum.inl (i, j))))
    let C : Matrix (Fin c) (Fin c) ℂ := Matrix.of fun i j => z (eN (Sum.inr (Sum.inr (i, j))))
    have hq_ev : MvPolynomial.eval z q = A.det * B.det * C.det := by
      simp only [q, qA, qB, qC, map_mul, RingHom.map_det]
      congr 1
      · congr 1
        · congr 1; ext i j; simp [A]
        · congr 1; ext i j; simp [B]
      · congr 1; ext i j; simp [C]
    rw [hq_ev] at hz
    have hAdet : A.det ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
    have hBdet : B.det ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
    have hCdet : C.det ≠ 0 := right_ne_zero_of_mul hz
    let g : GL3 a b c :=
      (Matrix.GeneralLinearGroup.mkOfDetNeZero A hAdet,
       Matrix.GeneralLinearGroup.mkOfDetNeZero B hBdet,
       Matrix.GeneralLinearGroup.mkOfDetNeZero C hCdet)
    refine ⟨glAction3 g S, ⟨g, rfl⟩, ?_⟩
    ext d
    simp [toVec, glAction3_apply, map3_apply, Φ, A, B, C, g]
  have hball_vec : Metric.ball (toVec T₀) r ⊆
      {x : Fin D → ℂ | ∃ z : Fin N → ℂ, MvPolynomial.eval z q ≠ 0 ∧
        x = fun d => MvPolynomial.eval z (Φ d)} := by
    intro x hx
    have hxT : ofVec x ∈ Metric.ball T₀ r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      rw [dist_pi_lt_iff hr]
      intro j
      rw [dist_pi_lt_iff hr]
      intro k
      have hx' := (dist_pi_lt_iff hr).mp hx (eD (i, j, k))
      simpa [ofVec, toVec] using hx'
    rcases hball hxT with ⟨g, hg⟩
    let z : Fin N → ℂ := fun n => match eN.symm n with
      | Sum.inl (i, j) => g.1.1 i j
      | Sum.inr (Sum.inl (i, j)) => g.2.1.1 i j
      | Sum.inr (Sum.inr (i, j)) => g.2.2.1 i j
    refine ⟨z, ?_, ?_⟩
    · have hdetA : MvPolynomial.eval z qA = g.1.1.det := by
        simp only [qA, RingHom.map_det]
        congr 1; ext i j; simp [z]
      have hdetB : MvPolynomial.eval z qB = g.2.1.1.det := by
        simp only [qB, RingHom.map_det]
        congr 1; ext i j; simp [z]
      have hdetC : MvPolynomial.eval z qC = g.2.2.1.det := by
        simp only [qC, RingHom.map_det]
        congr 1; ext i j; simp [z]
      simp only [q, map_mul, hdetA, hdetB, hdetC]
      exact mul_ne_zero (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero g.1)
        (Matrix.GeneralLinearGroup.det_ne_zero g.2.1))
        (Matrix.GeneralLinearGroup.det_ne_zero g.2.2)
    · ext d
      have hpx := congrFun (congrFun (congrFun hg (eD.symm d).1) (eD.symm d).2.1) (eD.symm d).2.2
      simp only [ofVec, eD.apply_symm_apply, glAction3_apply, map3_apply] at hpx
      rw [← hpx]
      simp [Φ, z]
  rw [Metric.dense_iff]
  intro T ε hε
  have hmem_vec : toVec T ∈ closure {x : Fin D → ℂ | ∃ z : Fin N → ℂ, MvPolynomial.eval z q ≠ 0 ∧
      x = fun d => MvPolynomial.eval z (Φ d)} := by
    refine mem_closure_of_mem_zeroLocus_ker Φ q hq_ne (toVec T) fun P hP => ?_
    have hP0 : P = 0 := mvPolynomial_eq_zero_of_eval_ball (toVec T₀) hr P fun x hx => by
      rcases hball_vec hx with ⟨z, hz, rfl⟩
      exact hP z hz
    rw [hP0, map_zero]
  have hmem_im : toVec T ∈ closure (toVec '' glOrbit3 S) := closure_mono him_sub hmem_vec
  have hmem_T : T ∈ closure (glOrbit3 S) := by
    have himg := image_closure_subset_closure_image hofVec_cont ⟨toVec T, hmem_im, rfl⟩
    rw [hofVec_toVec T] at himg
    refine closure_mono ?_ himg
    rintro _ ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    rw [hofVec_toVec]
    exact hx
  rcases Metric.mem_closure_iff.mp hmem_T ε hε with ⟨y, hy, hdist⟩
  exact ⟨y, by simpa [Metric.mem_ball, dist_comm] using hdist, hy⟩

private def rectBlockZ {m n : ℕ} (X Y : Fin m → Fin (n + 1) → ℂ) (i' j' : ℕ) : ℂ :=
  if h : 1 ≤ i' ∧ i' < m ∧ j' < n + 1 then
    X ⟨i', h.2.1⟩ ⟨j', h.2.2⟩ - Y ⟨i' - 1, by omega⟩ ⟨j', h.2.2⟩
  else 0

private theorem rectBlockZ_add {m n : ℕ} (X₁ Y₁ X₂ Y₂ : Fin m → Fin (n + 1) → ℂ) (i' j' : ℕ) :
    rectBlockZ (X₁ + X₂) (Y₁ + Y₂) i' j' = rectBlockZ X₁ Y₁ i' j' + rectBlockZ X₂ Y₂ i' j' := by
  unfold rectBlockZ
  split_ifs
  · simp only [Pi.add_apply]; ring
  · ring

private theorem rectBlockZ_smul {m n : ℕ} (r : ℂ) (X Y : Fin m → Fin (n + 1) → ℂ) (i' j' : ℕ) :
    rectBlockZ (r • X) (r • Y) i' j' = r * rectBlockZ X Y i' j' := by
  unfold rectBlockZ
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]; ring
  · ring

private def rectBlockB {m n : ℕ} (X Y : Fin m → Fin (n + 1) → ℂ) (i : Fin m) (j : Fin n) : ℂ :=
  if n - j.1 ≤ m - 1 - i.1 then
    - ∑ t ∈ Finset.range (n - j.1), rectBlockZ X Y (i.1 + 1 + t) (j.1 + 1 + t)
  else if i.1 ≤ j.1 then
    ∑ t ∈ Finset.range i.1, rectBlockZ X Y (t + 1) (j.1 - i.1 + 1 + t)
  else
    ∑ t ∈ Finset.range (j.1 + 1), rectBlockZ X Y (i.1 - j.1 + t) t

private theorem rectBlockB_add {m n : ℕ} (X₁ Y₁ X₂ Y₂ : Fin m → Fin (n + 1) → ℂ)
    (i : Fin m) (j : Fin n) :
    rectBlockB (X₁ + X₂) (Y₁ + Y₂) i j = rectBlockB X₁ Y₁ i j + rectBlockB X₂ Y₂ i j := by
  unfold rectBlockB
  split_ifs
  · simp_rw [rectBlockZ_add, Finset.sum_add_distrib]; ring
  · simp_rw [rectBlockZ_add, Finset.sum_add_distrib]
  · simp_rw [rectBlockZ_add, Finset.sum_add_distrib]

private theorem rectBlockB_smul {m n : ℕ} (r : ℂ) (X Y : Fin m → Fin (n + 1) → ℂ)
    (i : Fin m) (j : Fin n) :
    rectBlockB (r • X) (r • Y) i j = r * rectBlockB X Y i j := by
  unfold rectBlockB
  split_ifs
  · simp_rw [rectBlockZ_smul, ← Finset.mul_sum]; ring
  · simp_rw [rectBlockZ_smul, ← Finset.mul_sum]
  · simp_rw [rectBlockZ_smul, ← Finset.mul_sum]

private def rectBlockW {m n : ℕ} (X Y : Fin m → Fin (n + 1) → ℂ) (i : Fin (m + 1))
    (j : Fin (n + 1)) : ℂ :=
  Fin.cases
    (if hm : 0 < m then
      X ⟨0, hm⟩ j - (if hj : j.1 < n then rectBlockB X Y ⟨0, hm⟩ ⟨j.1, hj⟩ else 0)
    else 0)
    (fun i' => Y i' j - (if hj : 0 < j.1 then rectBlockB X Y i' ⟨j.1 - 1, by omega⟩ else 0)) i

private theorem rectBlockW_add {m n : ℕ} (X₁ Y₁ X₂ Y₂ : Fin m → Fin (n + 1) → ℂ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    rectBlockW (X₁ + X₂) (Y₁ + Y₂) i j = rectBlockW X₁ Y₁ i j + rectBlockW X₂ Y₂ i j := by
  unfold rectBlockW
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp only [Fin.cases_zero]
    split_ifs
    · simp only [Pi.add_apply, rectBlockB_add]; ring
    · simp only [Pi.add_apply]; ring
    · ring
  · simp only [Fin.cases_succ]
    split_ifs
    · simp only [Pi.add_apply, rectBlockB_add]; ring
    · simp only [Pi.add_apply]; ring

private theorem rectBlockW_smul {m n : ℕ} (r : ℂ) (X Y : Fin m → Fin (n + 1) → ℂ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    rectBlockW (r • X) (r • Y) i j = r * rectBlockW X Y i j := by
  unfold rectBlockW
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp only [Fin.cases_zero]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, rectBlockB_smul]; ring
    · simp only [Pi.smul_apply, smul_eq_mul]; ring
    · ring
  · simp only [Fin.cases_succ]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, rectBlockB_smul]; ring
    · simp only [Pi.smul_apply, smul_eq_mul]; ring

private theorem rectBlock_solves {m n : ℕ} (hmn : m ≤ n + 1) (X Y : Fin m → Fin (n + 1) → ℂ) :
    (∀ (i : Fin m) (j : Fin (n + 1)),
      (if hj : j.1 < n then rectBlockB X Y i ⟨j.1, hj⟩ else 0) +
        rectBlockW X Y i.castSucc j = X i j) ∧
    (∀ (i : Fin m) (j : Fin (n + 1)),
      (if hj : 0 < j.1 then rectBlockB X Y i ⟨j.1 - 1, by omega⟩ else 0) +
        rectBlockW X Y i.succ j = Y i j) := by
  let B := rectBlockB X Y
  let W := rectBlockW X Y
  have hrec : ∀ (i : ℕ) (hi1 : i + 1 < m) (j : Fin (n + 1)),
      (if hj : j.1 < n then B ⟨i + 1, hi1⟩ ⟨j.1, hj⟩ else 0) -
        (if hj0 : 0 < j.1 then B ⟨i, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0) =
        rectBlockZ X Y (i + 1) j.1 := by
    intro i hi1 j
    have hZ_eq : rectBlockZ X Y (i + 1) j.1 = X ⟨i + 1, hi1⟩ j - Y ⟨i, by omega⟩ j := by
      simp [rectBlockZ, hi1, show j.1 < n + 1 from j.isLt]
    by_cases hjn : j.1 < n
    · simp only [hjn, ↓reduceDIte]
      by_cases hj0 : 0 < j.1
      · simp only [hj0, ↓reduceDIte]
        by_cases hcase : n - j.1 ≤ m - 1 - (i + 1)
        · have hcase' : n - (j.1 - 1) ≤ m - 1 - i := by omega
          have hL : B ⟨i + 1, hi1⟩ ⟨j.1, hjn⟩ =
              - ∑ t ∈ Finset.range (n - j.1), rectBlockZ X Y (i + 1 + 1 + t) (j.1 + 1 + t) := by
            simp [B, rectBlockB, hcase]
          have hR : B ⟨i, by omega⟩ ⟨j.1 - 1, by omega⟩ =
              - ∑ t ∈ Finset.range (n - (j.1 - 1)),
                rectBlockZ X Y (i + 1 + t) (j.1 - 1 + 1 + t) := by
            simp [B, rectBlockB, hcase']
          rw [hL, hR]
          have hrange : n - (j.1 - 1) = (n - j.1) + 1 := by omega
          rw [hrange, Finset.sum_range_succ']
          have hshift : ∑ t ∈ Finset.range (n - j.1),
              rectBlockZ X Y (i + 1 + (t + 1)) (j.1 - 1 + 1 + (t + 1)) =
              ∑ t ∈ Finset.range (n - j.1), rectBlockZ X Y (i + 1 + 1 + t) (j.1 + 1 + t) :=
            Finset.sum_congr rfl fun t _ => by congr 1 <;> omega
          rw [hshift]
          have h0 : rectBlockZ X Y (i + 1 + 0) (j.1 - 1 + 1 + 0) = rectBlockZ X Y (i + 1) j.1 := by
            congr 1; omega
          rw [h0]; ring
        · have hcase' : ¬ n - (j.1 - 1) ≤ m - 1 - i := by omega
          by_cases hij : i + 1 ≤ j.1
          · have hij' : i ≤ j.1 - 1 := by omega
            have hL : B ⟨i + 1, hi1⟩ ⟨j.1, hjn⟩ =
                ∑ t ∈ Finset.range (i + 1), rectBlockZ X Y (t + 1) (j.1 - (i + 1) + 1 + t) := by
              simp [B, rectBlockB, hcase, hij]
            have hR : B ⟨i, by omega⟩ ⟨j.1 - 1, by omega⟩ =
                ∑ t ∈ Finset.range i, rectBlockZ X Y (t + 1) (j.1 - 1 - i + 1 + t) := by
              simp [B, rectBlockB, hcase', hij']
            rw [hL, hR, Finset.sum_range_succ]
            have hsame : ∑ t ∈ Finset.range i, rectBlockZ X Y (t + 1) (j.1 - (i + 1) + 1 + t) =
                ∑ t ∈ Finset.range i, rectBlockZ X Y (t + 1) (j.1 - 1 - i + 1 + t) :=
              Finset.sum_congr rfl fun t _ => by congr 1; omega
            rw [hsame]
            have hlast : rectBlockZ X Y (i + 1) (j.1 - (i + 1) + 1 + i) =
                rectBlockZ X Y (i + 1) j.1 := by congr 1; omega
            rw [hlast]; ring
          · have hij' : ¬ i ≤ j.1 - 1 := by omega
            have hL : B ⟨i + 1, hi1⟩ ⟨j.1, hjn⟩ =
                ∑ t ∈ Finset.range (j.1 + 1), rectBlockZ X Y (i + 1 - j.1 + t) t := by
              simp [B, rectBlockB, hcase, hij]
            have hR : B ⟨i, by omega⟩ ⟨j.1 - 1, by omega⟩ =
                ∑ t ∈ Finset.range (j.1 - 1 + 1), rectBlockZ X Y (i - (j.1 - 1) + t) t := by
              simp [B, rectBlockB, hcase', hij']
            rw [hL, hR]
            have hj_eq : j.1 - 1 + 1 = j.1 := by omega
            rw [hj_eq, Finset.sum_range_succ]
            have hsame : ∑ t ∈ Finset.range j.1, rectBlockZ X Y (i + 1 - j.1 + t) t =
                ∑ t ∈ Finset.range j.1, rectBlockZ X Y (i - (j.1 - 1) + t) t :=
              Finset.sum_congr rfl fun t _ => by congr 1; omega
            rw [hsame]
            have hlast : rectBlockZ X Y (i + 1 - j.1 + j.1) j.1 =
                rectBlockZ X Y (i + 1) j.1 := by congr 1; omega
            rw [hlast]; ring
      · have hj0_eq : j.1 = 0 := by omega
        simp only [hj0, ↓reduceDIte]
        have hcase : ¬ n - j.1 ≤ m - 1 - (i + 1) := by omega
        have hij : ¬ i + 1 ≤ j.1 := by omega
        have hL : B ⟨i + 1, hi1⟩ ⟨j.1, hjn⟩ =
            ∑ t ∈ Finset.range (j.1 + 1), rectBlockZ X Y (i + 1 - j.1 + t) t := by
          simp [B, rectBlockB, hcase, hij]
        rw [hL, hj0_eq]
        simp [sub_zero]
    · simp only [hjn, ↓reduceDIte]
      have hj_eq : j.1 = n := by omega
      have hn_pos : 0 < n := by omega
      have hj0' : 0 < j.1 := by omega
      simp only [hj0', ↓reduceDIte]
      have hcase' : n - (j.1 - 1) ≤ m - 1 - i := by omega
      have hR : B ⟨i, by omega⟩ ⟨j.1 - 1, by omega⟩ =
          - ∑ t ∈ Finset.range (n - (j.1 - 1)), rectBlockZ X Y (i + 1 + t) (j.1 - 1 + 1 + t) := by
        simp [B, rectBlockB, hcase']
      rw [hR, hj_eq]
      have h1 : n - (n - 1) = 1 := by omega
      rw [h1, Finset.sum_range_one]
      have h2 : n - 1 + 1 + 0 = n := by omega
      rw [h2]; simp
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · by_cases hi0 : i.1 = 0
    · have hm : 0 < m := Nat.pos_of_ne_zero (by omega)
      have hi_eq : i = ⟨0, hm⟩ := Fin.ext hi0
      have hcast : i.castSucc = 0 := Fin.ext hi0
      rw [hcast]
      simp only [rectBlockW, Fin.cases_zero, hm, ↓reduceDIte, ← hi_eq]
      ring
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hk1 : k + 1 < m := by omega
      let i' : Fin m := ⟨k, by omega⟩
      have hw : W i.castSucc j = W i'.succ j := by
        congr 1; ext; simp [i', hk]
      dsimp only [W] at hw
      rw [hw]
      simp only [rectBlockW, Fin.cases_succ]
      have hr := hrec k hk1 j
      have hZ_eq : rectBlockZ X Y (k + 1) j.1 = X i j - Y i' j := by
        simp only [rectBlockZ, i', hk1, j.isLt, Nat.le_add_left, and_self, ↓reduceDIte]
        have heq1 : (⟨k + 1, hk1⟩ : Fin m) = i := Fin.ext hk.symm
        have heq2 : (⟨k + 1 - 1, by omega⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext (by simp)
        have heq3 : (⟨j.1, j.isLt⟩ : Fin (n + 1)) = j := Fin.ext rfl
        rw [heq1, heq2, heq3]
      rw [hZ_eq] at hr
      have hi_mk : i = ⟨k + 1, hk1⟩ := Fin.ext hk
      have hB_eq : (if hj : j.1 < n then rectBlockB X Y i ⟨j.1, hj⟩ else 0) =
          (if hj : j.1 < n then B ⟨k + 1, hk1⟩ ⟨j.1, hj⟩ else 0) := by
        dsimp only [B]; rw [hi_mk]
      rw [hB_eq]
      linear_combination hr
  · simp only [rectBlockW, Fin.cases_succ]
    ring

private theorem exists_open_ball_of_right_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S : F) (B : F →L[ℂ] F →L[ℂ] F) :
    HasStrictFDerivAt (fun x : F => S + x + B x x) (ContinuousLinearMap.id ℂ F) 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO]
  have hsub : ∀ p : F × F,
      (S + p.1 + B p.1 p.1) - (S + p.2 + B p.2 p.2) - (ContinuousLinearMap.id ℂ F) (p.1 - p.2) =
      B (p.1 - p.2) p.1 + B p.2 (p.1 - p.2) := fun p => by
    have hlin : B p.1 p.1 - B p.2 p.2 = B (p.1 - p.2) p.1 + B p.2 (p.1 - p.2) := by
      simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
      abel
    have hstep : S + p.1 + B p.1 p.1 - (S + p.2 + B p.2 p.2) -
        (ContinuousLinearMap.id ℂ F) (p.1 - p.2) = B p.1 p.1 - B p.2 p.2 := by
      simp only [ContinuousLinearMap.id_apply]
      abel
    rw [hstep, hlin]
  simp_rw [hsub]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let C : ℝ := ‖B‖ + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := c / (2 * C)
  have hδ_pos : 0 < δ := div_pos hc (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun p hp => ?_⟩
  change dist p (0 : F × F) < δ at hp
  rw [dist_zero_right] at hp
  have hp1 : ‖p.1‖ < δ := lt_of_le_of_lt (norm_fst_le p) hp
  have hp2 : ‖p.2‖ < δ := lt_of_le_of_lt (norm_snd_le p) hp
  calc
    ‖B (p.1 - p.2) p.1 + B p.2 (p.1 - p.2)‖
        ≤ ‖B (p.1 - p.2) p.1‖ + ‖B p.2 (p.1 - p.2)‖ := norm_add_le _ _
    _ ≤ ‖B (p.1 - p.2)‖ * ‖p.1‖ + ‖B p.2‖ * ‖p.1 - p.2‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ (‖B‖ * ‖p.1 - p.2‖) * ‖p.1‖ + (‖B‖ * ‖p.2‖) * ‖p.1 - p.2‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ = ‖B‖ * (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖ := by ring
    _ ≤ C * (2 * δ) * ‖p.1 - p.2‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = c * ‖p.1 - p.2‖ := by dsimp only [δ]; field_simp

private theorem exists_dense_glOrbit3_of_lt {b c : ℕ} (_hb : 1 ≤ b) (hbc : b < c) :
    ∃ S : Tensor3 2 b c, Dense (glOrbit3 S) := by
  let k : ℕ := c - b
  have hk_pos : 0 < k := by omega
  let d : Fin k → ℕ := fun p => b / k + if p.1 < b % k then 1 else 0
  have hd_sum : ∑ p : Fin k, d p = b := by
    have hsplit : ∑ p : Fin k, d p =
        (∑ _p : Fin k, b / k) + ∑ p : Fin k, (if p.1 < b % k then 1 else 0) := by
      simp [d, Finset.sum_add_distrib]
    rw [hsplit, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hrem : ∑ p : Fin k, (if p.1 < b % k then 1 else 0) = b % k := by
      rw [Fin.sum_univ_eq_sum_range (fun p => if p < b % k then 1 else 0)]
      have hle : b % k ≤ k := le_of_lt (Nat.mod_lt b hk_pos)
      rw [← Finset.card_filter]
      have hfilt : (Finset.range k).filter (fun p => p < b % k) = Finset.range (b % k) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
    rw [hrem, Nat.div_add_mod]
  have hdc_sum : ∑ p : Fin k, (d p + 1) = c := by
    rw [Finset.sum_add_distrib, hd_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    omega
  have hd_diff : ∀ p q : Fin k, d p ≤ d q + 1 := fun p q => by
    dsimp only [d]; split_ifs <;> omega
  let eB : (p : Fin k) × Fin (d p) ≃ Fin b := finSigmaFinEquiv.trans (finCongr hd_sum)
  let eC : (p : Fin k) × Fin (d p + 1) ≃ Fin c := finSigmaFinEquiv.trans (finCongr hdc_sum)
  let S : Tensor3 2 b c := fun i j l =>
    let pj := eB.symm j
    let pl := eC.symm l
    if pj.1 = pl.1 ∧ (i : ℕ) + (pj.2 : ℕ) = (pl.2 : ℕ) then 1 else 0
  let L₁ : Tensor3 2 b c →ₗ[ℂ] Matrix (Fin b) (Fin b) ℂ :=
    { toFun := fun T => Matrix.of fun j₁ j₂ =>
        let p := eB.symm j₁
        let q := eB.symm j₂
        let X : Fin (d p.1) → Fin (d q.1 + 1) → ℂ := fun i' j' =>
          T 0 (eB ⟨p.1, i'⟩) (eC ⟨q.1, j'⟩)
        let Y : Fin (d p.1) → Fin (d q.1 + 1) → ℂ := fun i' j' =>
          T 1 (eB ⟨p.1, i'⟩) (eC ⟨q.1, j'⟩)
        rectBlockB X Y p.2 q.2
      map_add' := fun T₁ T₂ => by
        ext j₁ j₂
        dsimp only [Matrix.of_apply, Matrix.add_apply]
        simp only [Pi.add_apply]
        exact rectBlockB_add
          (fun i' j' => T₁ 0 (eB ⟨(eB.symm j₁).1, i'⟩) (eC ⟨(eB.symm j₂).1, j'⟩))
          (fun i' j' => T₁ 1 (eB ⟨(eB.symm j₁).1, i'⟩) (eC ⟨(eB.symm j₂).1, j'⟩))
          (fun i' j' => T₂ 0 (eB ⟨(eB.symm j₁).1, i'⟩) (eC ⟨(eB.symm j₂).1, j'⟩))
          (fun i' j' => T₂ 1 (eB ⟨(eB.symm j₁).1, i'⟩) (eC ⟨(eB.symm j₂).1, j'⟩))
          (eB.symm j₁).2 (eB.symm j₂).2
      map_smul' := fun r T => by
        ext j₁ j₂
        dsimp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        exact rectBlockB_smul r
          (fun i' j' => T 0 (eB ⟨(eB.symm j₁).1, i'⟩) (eC ⟨(eB.symm j₂).1, j'⟩))
          (fun i' j' => T 1 (eB ⟨(eB.symm j₁).1, i'⟩) (eC ⟨(eB.symm j₂).1, j'⟩))
          (eB.symm j₁).2 (eB.symm j₂).2 }
  let L₂ : Tensor3 2 b c →ₗ[ℂ] Matrix (Fin c) (Fin c) ℂ :=
    { toFun := fun T => Matrix.of fun l₂ l₁ =>
        let p := eC.symm l₁
        let q := eC.symm l₂
        let X : Fin (d p.1) → Fin (d q.1 + 1) → ℂ := fun i' j' =>
          T 0 (eB ⟨p.1, i'⟩) (eC ⟨q.1, j'⟩)
        let Y : Fin (d p.1) → Fin (d q.1 + 1) → ℂ := fun i' j' =>
          T 1 (eB ⟨p.1, i'⟩) (eC ⟨q.1, j'⟩)
        rectBlockW X Y p.2 q.2
      map_add' := fun T₁ T₂ => by
        ext l₂ l₁
        dsimp only [Matrix.of_apply, Matrix.add_apply]
        simp only [Pi.add_apply]
        exact rectBlockW_add
          (fun i' j' => T₁ 0 (eB ⟨(eC.symm l₁).1, i'⟩) (eC ⟨(eC.symm l₂).1, j'⟩))
          (fun i' j' => T₁ 1 (eB ⟨(eC.symm l₁).1, i'⟩) (eC ⟨(eC.symm l₂).1, j'⟩))
          (fun i' j' => T₂ 0 (eB ⟨(eC.symm l₁).1, i'⟩) (eC ⟨(eC.symm l₂).1, j'⟩))
          (fun i' j' => T₂ 1 (eB ⟨(eC.symm l₁).1, i'⟩) (eC ⟨(eC.symm l₂).1, j'⟩))
          (eC.symm l₁).2 (eC.symm l₂).2
      map_smul' := fun r T => by
        ext l₂ l₁
        dsimp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        exact rectBlockW_smul r
          (fun i' j' => T 0 (eB ⟨(eC.symm l₁).1, i'⟩) (eC ⟨(eC.symm l₂).1, j'⟩))
          (fun i' j' => T 1 (eB ⟨(eC.symm l₁).1, i'⟩) (eC ⟨(eC.symm l₂).1, j'⟩))
          (eC.symm l₁).2 (eC.symm l₂).2 }
  have hderiv_eq : ∀ T : Tensor3 2 b c,
      map3 1 (L₁ T) 1 S + map3 1 1 (L₂ T) S = T := by
    intro T
    ext i j l
    have heB : ∀ r : (p : Fin k) × Fin (d p), eB.symm (eB r) = r := fun r => eB.symm_apply_apply r
    have heC : ∀ r : (p : Fin k) × Fin (d p + 1), eC.symm (eC r) = r :=
      fun r => eC.symm_apply_apply r
    have hL₁_eval : ∀ (j₁ : Fin b) (x : (r : Fin k) × Fin (d r)),
        L₁ T j₁ (eB x) =
          rectBlockB (fun i' j' => T 0 (eB ⟨(eB.symm j₁).1, i'⟩) (eC ⟨x.1, j'⟩))
            (fun i' j' => T 1 (eB ⟨(eB.symm j₁).1, i'⟩) (eC ⟨x.1, j'⟩))
            (eB.symm j₁).2 x.2 := by
      intro j₁ x
      dsimp only [L₁, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      generalize hq' : eB.symm (eB x) = q'
      have hx : q' = x := hq'.symm.trans (heB x)
      subst hx
      rfl
    have hL₂_eval : ∀ (l₂ : Fin c) (x : (r : Fin k) × Fin (d r + 1)),
        L₂ T l₂ (eC x) =
          rectBlockW (fun i' j' => T 0 (eB ⟨x.1, i'⟩) (eC ⟨(eC.symm l₂).1, j'⟩))
            (fun i' j' => T 1 (eB ⟨x.1, i'⟩) (eC ⟨(eC.symm l₂).1, j'⟩))
            x.2 (eC.symm l₂).2 := by
      intro l₂ x
      dsimp only [L₂, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      generalize hp' : eC.symm (eC x) = p'
      have hx : p' = x := hp'.symm.trans (heC x)
      subst hx
      rfl
    let p := eB.symm j
    let q := eC.symm l
    let X : Fin (d p.1) → Fin (d q.1 + 1) → ℂ := fun i' j' =>
      T 0 (eB ⟨p.1, i'⟩) (eC ⟨q.1, j'⟩)
    let Y : Fin (d p.1) → Fin (d q.1 + 1) → ℂ := fun i' j' =>
      T 1 (eB ⟨p.1, i'⟩) (eC ⟨q.1, j'⟩)
    have hS_one : ∀ i' : Fin 2, map3 (1 : Matrix (Fin 2) (Fin 2) ℂ) (L₁ T) 1 S i' j l =
        ∑ j' : Fin b, L₁ T j j' * S i' j' l := fun i' => by
      simp only [map3_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i']
      · refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_eq_single l]
        · simp
        · intro k' _ hk'; simp [hk'.symm]
        · intro hm; exact absurd (Finset.mem_univ l) hm
      · intro i'' _ hi''; simp [hi''.symm]
      · intro hm; exact absurd (Finset.mem_univ i') hm
    have hS_two : ∀ i' : Fin 2, map3 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 (L₂ T) S i' j l =
        ∑ l' : Fin c, L₂ T l l' * S i' j l' := fun i' => by
      simp only [map3_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i']
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj'.symm]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      · intro i'' _ hi''; simp [hi''.symm]
      · intro hm; exact absurd (Finset.mem_univ i') hm
    simp only [Pi.add_apply, hS_one, hS_two]
    fin_cases i
    · change (∑ j' : Fin b, L₁ T j j' * S 0 j' l) +
          (∑ l' : Fin c, L₂ T l l' * S 0 j l') = T 0 j l
      have hj_sum : (∑ j' : Fin b, L₁ T j j' * S 0 j' l) =
          if hjn : q.2.1 < d q.1 then rectBlockB X Y p.2 ⟨q.2.1, hjn⟩ else 0 := by
        rw [← eB.sum_comp]
        by_cases hjn : q.2.1 < d q.1
        · simp only [hjn, ↓reduceDIte]
          rw [Finset.sum_eq_single (⟨q.1, ⟨q.2.1, hjn⟩⟩ : (r : Fin k) × Fin (d r))]
          · have hS1 : S 0 (eB ⟨q.1, ⟨q.2.1, hjn⟩⟩) l = 1 := by
              dsimp only [S]
              rw [heB]
              exact ite_eq_left ⟨rfl, by dsimp [q]; omega⟩
            rw [hS1, mul_one, hL₁_eval]
          · intro x _ hx
            have hS0 : S 0 (eB x) l = 0 := by
              dsimp only [S]
              rw [heB]
              apply ite_eq_right
              intro ⟨hpq, h2⟩
              apply hx
              cases x with | mk xf xs =>
                dsimp only [q] at hpq h2
                subst hpq
                simp only [Fin.val_zero, zero_add] at h2
                congr 1; exact Fin.ext h2
            rw [hS0, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [hjn, ↓reduceDIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hS0 : S 0 (eB x) l = 0 := by
            dsimp only [S]
            rw [heB]
            apply ite_eq_right
            intro ⟨hpq, h2⟩
            apply hjn
            simp only [Fin.val_zero, zero_add] at h2
            change x.1 = q.1 at hpq
            change x.2.1 = q.2.1 at h2
            rw [← h2, ← hpq]; exact x.2.isLt
          rw [hS0, mul_zero]
      have hl_sum : (∑ l' : Fin c, L₂ T l l' * S 0 j l') = rectBlockW X Y p.2.castSucc q.2 := by
        rw [← eC.sum_comp]
        have hlt : p.2.1 < d p.1 + 1 := Nat.lt_succ_of_lt p.2.isLt
        rw [Finset.sum_eq_single (⟨p.1, ⟨p.2.1, hlt⟩⟩ : (r : Fin k) × Fin (d r + 1))]
        · have hS1 : S 0 j (eC ⟨p.1, ⟨p.2.1, hlt⟩⟩) = 1 := by
            dsimp only [S]
            rw [heC]
            exact ite_eq_left ⟨rfl, by dsimp [p]; omega⟩
          rw [hS1, mul_one, hL₂_eval]
          rfl
        · intro x _ hx
          have hS0 : S 0 j (eC x) = 0 := by
            dsimp only [S]
            rw [heC]
            apply ite_eq_right
            intro ⟨hpq, h2⟩
            apply hx
            cases x with | mk xf xs =>
              dsimp only [p] at hpq h2
              subst hpq
              simp only [Fin.val_zero, zero_add] at h2
              congr 1; exact Fin.ext h2.symm
          rw [hS0, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hj_sum, hl_sum, (rectBlock_solves (hd_diff p.1 q.1) X Y).1 p.2 q.2]
      dsimp only [X, p, q]; rw [eB.apply_symm_apply, eC.apply_symm_apply]
    · change (∑ j' : Fin b, L₁ T j j' * S 1 j' l) +
          (∑ l' : Fin c, L₂ T l l' * S 1 j l') = T 1 j l
      have hj_sum : (∑ j' : Fin b, L₁ T j j' * S 1 j' l) =
          if hj0 : 0 < q.2.1 then rectBlockB X Y p.2 ⟨q.2.1 - 1, by omega⟩ else 0 := by
        rw [← eB.sum_comp]
        by_cases hj0 : 0 < q.2.1
        · by_cases hjn : q.2.1 - 1 < d q.1
          · simp only [hj0, ↓reduceDIte]
            rw [Finset.sum_eq_single (⟨q.1, ⟨q.2.1 - 1, hjn⟩⟩ : (r : Fin k) × Fin (d r))]
            · have hS1 : S 1 (eB ⟨q.1, ⟨q.2.1 - 1, hjn⟩⟩) l = 1 := by
                have hq_pos : 0 < (eC.symm l).2.1 := hj0
                dsimp only [S]
                rw [heB]
                exact ite_eq_left ⟨rfl, by dsimp [q]; omega⟩
              rw [hS1, mul_one, hL₁_eval]
            · intro x _ hx
              have hS0 : S 1 (eB x) l = 0 := by
                dsimp only [S]
                rw [heB]
                apply ite_eq_right
                intro ⟨hpq, h2⟩
                apply hx
                cases x with | mk xf xs =>
                  dsimp only [q] at hpq h2
                  subst hpq
                  change (1 : ℕ) + xs.1 = q.2.1 at h2
                  congr 1; exact Fin.ext (by dsimp; omega)
              rw [hS0, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · exfalso; have := q.2.isLt; omega
        · simp only [hj0, ↓reduceDIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          have hS0 : S 1 (eB x) l = 0 := by
            dsimp only [S]
            rw [heB]
            apply ite_eq_right
            intro ⟨_, h2⟩
            change (1 : ℕ) + x.2.1 = q.2.1 at h2
            omega
          rw [hS0, mul_zero]
      have hl_sum : (∑ l' : Fin c, L₂ T l l' * S 1 j l') = rectBlockW X Y p.2.succ q.2 := by
        rw [← eC.sum_comp]
        have hlt : p.2.1 + 1 < d p.1 + 1 := Nat.succ_lt_succ p.2.isLt
        rw [Finset.sum_eq_single (⟨p.1, ⟨p.2.1 + 1, hlt⟩⟩ : (r : Fin k) × Fin (d r + 1))]
        · have hS1 : S 1 j (eC ⟨p.1, ⟨p.2.1 + 1, hlt⟩⟩) = 1 := by
            dsimp only [S]
            rw [heC]
            exact ite_eq_left ⟨rfl, by dsimp [p]; omega⟩
          rw [hS1, mul_one, hL₂_eval]
          rfl
        · intro x _ hx
          have hS0 : S 1 j (eC x) = 0 := by
            dsimp only [S]
            rw [heC]
            apply ite_eq_right
            intro ⟨hpq, h2⟩
            apply hx
            cases x with | mk xf xs =>
              dsimp only [p] at hpq h2
              subst hpq
              change (1 : ℕ) + p.2.1 = xs.1 at h2
              congr 1; exact Fin.ext (by dsimp; omega)
          rw [hS0, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hj_sum, hl_sum, (rectBlock_solves (hd_diff p.1 q.1) X Y).2 p.2 q.2]
      dsimp only [Y, p, q]; rw [eB.apply_symm_apply, eC.apply_symm_apply]
  let B_fun (T₁ T₂ : Tensor3 2 b c) : Tensor3 2 b c := map3 1 (L₁ T₁) (L₂ T₂) S
  have hB_add₂ : ∀ T₁ X₁ X₂, B_fun T₁ (X₁ + X₂) = B_fun T₁ X₁ + B_fun T₁ X₂ := fun T₁ X₁ X₂ => by
    ext i j l
    simp only [B_fun, map3_apply, map_add, Matrix.add_apply, Pi.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
  have hB_smul₂ : ∀ T₁ (r : ℂ) X, B_fun T₁ (r • X) = r • B_fun T₁ X := fun T₁ r X => by
    ext i j l
    simp only [B_fun, map3_apply, map_smul, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hB_add₁ : ∀ T₁ T₂ X, B_fun (T₁ + T₂) X = B_fun T₁ X + B_fun T₂ X := fun T₁ T₂ X => by
    ext i j l
    simp only [B_fun, map3_apply, map_add, Matrix.add_apply, Pi.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib]
  have hB_smul₁ : ∀ (r : ℂ) T X, B_fun (r • T) X = r • B_fun T X := fun r T X => by
    ext i j l
    simp only [B_fun, map3_apply, map_smul, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  let B_lin : Tensor3 2 b c →ₗ[ℂ] Tensor3 2 b c →L[ℂ] Tensor3 2 b c :=
    { toFun := fun T₁ =>
        { toFun := fun T₂ => B_fun T₁ T₂
          map_add' := fun X₁ X₂ => hB_add₂ T₁ X₁ X₂
          map_smul' := fun r X => hB_smul₂ T₁ r X
          cont := LinearMap.continuous_of_finiteDimensional
            { toFun := fun T₂ => B_fun T₁ T₂
              map_add' := fun X₁ X₂ => hB_add₂ T₁ X₁ X₂
              map_smul' := fun r X => hB_smul₂ T₁ r X } }
      map_add' := fun T₁ T₂ => by
        ext X; exact congrFun (congrFun (congrFun (hB_add₁ T₁ T₂ X) _) _) _
      map_smul' := fun r T => by
        ext X; exact congrFun (congrFun (congrFun (hB_smul₁ r T X) _) _) _ }
  let B_cont : Tensor3 2 b c →L[ℂ] Tensor3 2 b c →L[ℂ] Tensor3 2 b c :=
    { toFun := B_lin
      map_add' := B_lin.map_add
      map_smul' := B_lin.map_smul
      cont := LinearMap.continuous_of_finiteDimensional B_lin }
  let f : Tensor3 2 b c → Tensor3 2 b c := fun T => S + T + B_cont T T
  have hf_eq : ∀ T : Tensor3 2 b c, f T = map3 1 (1 + L₁ T) (1 + L₂ T) S := fun T => by
    ext i j l
    have h1 : f T i j l = S i j l + T i j l + map3 1 (L₁ T) (L₂ T) S i j l := rfl
    have h2 : T i j l = map3 1 (L₁ T) 1 S i j l + map3 1 1 (L₂ T) S i j l :=
      congrFun (congrFun (congrFun (hderiv_eq T).symm i) j) l
    have h3 : S i j l = map3 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 S i j l :=
      congrFun (congrFun (congrFun (map3_one S).symm i) j) l
    rw [h1, h2, h3]
    simp only [map3_apply, Matrix.add_apply, Matrix.one_apply]
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    ring
  have hf_deriv : HasStrictFDerivAt f (ContinuousLinearEquiv.refl ℂ (Tensor3 2 b c) :
      Tensor3 2 b c →L[ℂ] Tensor3 2 b c) 0 := exists_open_ball_of_right_inv S B_cont
  have hL₁_cont : Continuous fun T : Tensor3 2 b c => (1 + L₁ T).det :=
    Continuous.matrix_det (continuous_const.add (LinearMap.continuous_of_finiteDimensional L₁))
  have hL₂_cont : Continuous fun T : Tensor3 2 b c => (1 + L₂ T).det :=
    Continuous.matrix_det (continuous_const.add (LinearMap.continuous_of_finiteDimensional L₂))
  have hdet_open : {T : Tensor3 2 b c | (1 + L₁ T).det ≠ 0 ∧
    (1 + L₂ T).det ≠ 0} ∈ 𝓝 (0 : Tensor3 2 b c) :=
    (isOpen_ne.preimage hL₁_cont |>.inter (isOpen_ne.preimage hL₂_cont)).mem_nhds
      ⟨by simp, by simp⟩
  have hcomb : ∀ᶠ y in 𝓝 (f 0),
      (1 + L₁ (hf_deriv.localInverse f _ 0 y)).det ≠ 0 ∧
      (1 + L₂ (hf_deriv.localInverse f _ 0 y)).det ≠ 0 ∧
      f (hf_deriv.localInverse f _ 0 y) = y := by
    have hloc1 : ∀ᶠ y in 𝓝 (f 0),
        (1 + L₁ (hf_deriv.localInverse f _ 0 y)).det ≠ 0 ∧
        (1 + L₂ (hf_deriv.localInverse f _ 0 y)).det ≠ 0 :=
      hf_deriv.localInverse_tendsto hdet_open
    have hloc2 := hf_deriv.eventually_right_inverse
    exact (Filter.Eventually.and hloc1 hloc2).mono fun _ h => ⟨h.1.1, h.1.2, h.2⟩
  have hev_mem : ∀ᶠ y in 𝓝 (f 0), y ∈ glOrbit3 S :=
    Filter.Eventually.mono hcomb fun y ⟨hy_det1, hy_det2, hy_inv⟩ => by
      let T := hf_deriv.localInverse f _ 0 y
      rw [← hy_inv, hf_eq]
      exact ⟨(1, Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + L₁ T) hy_det1,
        Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + L₂ T) hy_det2), rfl⟩
  have hf0 : f 0 = S := by simp [f]
  rw [hf0] at hev_mem
  rcases Metric.mem_nhds_iff.mp hev_mem with ⟨r, hr, hball⟩
  exact ⟨S, dense_of_ball_subset_glOrbit3 S S hr hball⟩

/-- For any `b ≠ c`, there exists a dense `GL`-orbit in `ℂ^2 ⊗ ℂ^b ⊗ ℂ^c` (Lemma 3.2). -/
theorem lemma_matrix_pencils {b c : ℕ} (hbc : b ≠ c) :
    ∃ S : Tensor3 2 b c, Dense (glOrbit3 S) := by
  by_cases hb0 : b = 0
  · subst hb0
    have : Subsingleton (Tensor3 2 0 c) :=
      ⟨fun x y => funext fun i => funext fun j => Fin.elim0 j⟩
    refine ⟨0, ?_⟩
    rw [Subsingleton.eq_univ_of_nonempty ⟨_, self_mem_glOrbit3 (0 : Tensor3 2 0 c)⟩]
    exact dense_univ
  by_cases hc0 : c = 0
  · subst hc0
    have : Subsingleton (Tensor3 2 b 0) :=
      ⟨fun x y => funext fun i => funext fun j => funext fun k => Fin.elim0 k⟩
    refine ⟨0, ?_⟩
    rw [Subsingleton.eq_univ_of_nonempty ⟨_, self_mem_glOrbit3 (0 : Tensor3 2 b 0)⟩]
    exact dense_univ
  rcases lt_or_gt_of_ne hbc with hlt | hgt
  · exact exists_dense_glOrbit3_of_lt (Nat.pos_of_ne_zero hb0) hlt
  · rcases exists_dense_glOrbit3_of_lt (Nat.pos_of_ne_zero hc0) hgt with ⟨S', hS'⟩
    let S : Tensor3 2 b c := fun i j k => S' i k j
    have himg : (fun X : Tensor3 2 c b => (fun i j k => X i k j : Tensor3 2 b c)) ''
        glOrbit3 S' ⊆ glOrbit3 S := by
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨(g.1, g.2.2, g.2.1), ?_⟩
      ext i j k
      simp only [glAction3_apply, map3_apply, S]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun j' _ => by ring
    refine ⟨S, ?_⟩
    rw [Metric.dense_iff]
    intro T ε hε
    let T' : Tensor3 2 c b := fun i k j => T i j k
    rcases Metric.dense_iff.mp hS' T' ε hε with ⟨X', hdist, hX'⟩
    refine ⟨fun i j k => X' i k j, ?_, himg ⟨X', hX', rfl⟩⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [dist_pi_lt_iff hε]
    intro j
    rw [dist_pi_lt_iff hε]
    intro k
    have hd := (dist_pi_lt_iff hε).mp hdist i
    have hd' := (dist_pi_lt_iff hε).mp hd k
    exact (dist_pi_lt_iff hε).mp hd' j

end Papers.arxiv_2503_22633
