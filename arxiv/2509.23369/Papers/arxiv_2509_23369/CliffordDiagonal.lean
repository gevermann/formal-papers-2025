module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Courchesne, Sébastien Tremblay,
   "Binary Representation in Multicomplex and Clifford Algebras", arXiv:2509.23369 (v1),
   https://arxiv.org/abs/2509.23369. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Perplex
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Papers.arxiv_2509_23369.DiagonalBasis
public import Papers.arxiv_2509_23369.HypercomplexXOR

/-!
# Clifford Algebras and Diagonal Basis Classification (Section 5)

Formalization of the Clifford-algebra diagonal basis classification (Proposition 16,
`main.tex:556-578`) of Derek Courchesne and Sébastien Tremblay,
*Binary Representation in Multicomplex and Clifford Algebras*, `arXiv:2509.23369v1`.

## Main declarations

- `cliffordSign`, `cliffordSignForm`, `cliffordHypercomplexBasis`: signature `(a, b)` quadratic
  form `∑ i : Fin a, v_i^2 - ∑ j : Fin b, v_{a+j}^2` and the `HypercomplexBasis` structure
  (`λ = -1`) on `CliffordAlgebra (cliffordSignForm K a b)`.
- `real_clifford_hasDiagBasis_iff`, `complex_clifford_hasDiagBasis_iff`: complete classification
  of real and complex Clifford algebras admitting a multiplicative diagonal basis
  (Proposition 16), together with explicit algebra isomorphisms (`cliffordRealZeroZeroEquiv`,
  `cliffordRealOneZeroEquiv`, `cliffordComplexZeroZeroEquiv`, `cliffordComplexOneZeroEquiv`,
  `cliffordComplexOneZeroRealEquiv`, `cliffordComplexZeroOneEquiv`,
  `cliffordComplexZeroOneRealEquiv`).

## Source correspondence

- `main.tex:556-561`: `cliffordSign`, `cliffordSignForm`, `cliffordHypercomplexBasis`.
- `main.tex:562-578` (Proposition 16): `real_clifford_hasDiagBasis_iff`,
  `complex_clifford_hasDiagBasis_iff`, `cliffordRealZeroZeroEquiv`, `cliffordRealOneZeroEquiv`,
  `cliffordComplexZeroZeroEquiv`, `cliffordComplexOneZeroEquiv`, `cliffordComplexOneZeroRealEquiv`,
  `cliffordComplexZeroOneEquiv`, `cliffordComplexZeroOneRealEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2509_23369

section CliffordHypercomplex

/-- Signature `(a, b)` sign vector on `Fin (a + b) → K`, taking `+1` on the first `a`
coordinates and `-1` on the last `b` coordinates. -/
def cliffordSign (K : Type*) [CommRing K] (a b : ℕ) : Fin (a + b) → K :=
  Fin.addCases (fun _ : Fin a ↦ (1 : K)) (fun _ : Fin b ↦ (-1 : K))

@[simp]
theorem cliffordSign_castAdd (K : Type*) [CommRing K] (a b : ℕ) (i : Fin a) :
    cliffordSign K a b (Fin.castAdd b i) = 1 :=
  Fin.addCases_left i

@[simp]
theorem cliffordSign_natAdd (K : Type*) [CommRing K] (a b : ℕ) (j : Fin b) :
    cliffordSign K a b (Fin.natAdd a j) = -1 :=
  Fin.addCases_right j

@[simp]
theorem cliffordSign_one_zero (K : Type*) [CommRing K] : cliffordSign K 1 0 0 = 1 :=
  cliffordSign_castAdd K 1 0 0

@[simp]
theorem cliffordSign_zero_one (K : Type*) [CommRing K] : cliffordSign K 0 1 0 = -1 :=
  cliffordSign_natAdd K 0 1 0

theorem cliffordSign_mem_negOne_one {K : Type*} [CommRing K] (a b : ℕ) (k : Fin (a + b)) :
    cliffordSign K a b k ∈ ({-1, 1} : Set K) := by
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp

theorem cliffordSign_mem_negOne_zero_one {K : Type*} [CommRing K] (a b : ℕ) (k : Fin (a + b)) :
    cliffordSign K a b k ∈ ({-1, 0, 1} : Set K) := by
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp

/-- Signature `(a, b)` quadratic form `∑ i : Fin a, v_i^2 - ∑ j : Fin b, v_{a+j}^2` on
`Fin (a + b) → K`. -/
noncomputable def cliffordSignForm (K : Type*) [CommRing K] (a b : ℕ) :
    QuadraticForm K (Fin (a + b) → K) :=
  QuadraticMap.weightedSumSquares K (cliffordSign K a b)

theorem cliffordSignForm_apply (K : Type*) [CommRing K] (a b : ℕ) (v : Fin (a + b) → K) :
    cliffordSignForm K a b v =
      ∑ i : Fin a, (v (Fin.castAdd b i)) ^ 2 - ∑ j : Fin b, (v (Fin.natAdd a j)) ^ 2 := by
  simp [cliffordSignForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_add, sq,
    sub_eq_add_neg]

@[simp]
theorem cliffordSignForm_single (K : Type*) [CommRing K] (a b : ℕ) (k : Fin (a + b)) :
    cliffordSignForm K a b (Pi.single k 1) = cliffordSign K a b k := by
  simp only [cliffordSignForm, QuadraticMap.weightedSumSquares_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro r _ hrk; simp [Pi.single_eq_of_ne hrk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private theorem cliffordSignForm_polar_single {K : Type*} [CommRing K] (a b : ℕ)
    {i j : Fin (a + b)} (hij : i ≠ j) :
    QuadraticMap.polar (cliffordSignForm K a b) (Pi.single i 1) (Pi.single j 1) = 0 := by
  simp only [QuadraticMap.polar, cliffordSignForm, QuadraticMap.weightedSumSquares_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hri : r = i
  · subst hri; simp [Pi.single_eq_of_ne hij]
  · by_cases hrj : r = j
    · subst hrj; simp [Pi.single_eq_of_ne hri]
    · simp [Pi.single_eq_of_ne hri, Pi.single_eq_of_ne hrj]

/-- Principal generators `u_k = ι(e_k)` of `CliffordAlgebra (cliffordSignForm K a b)`. -/
noncomputable def cliffordUnit (K : Type*) [CommRing K] (a b : ℕ) (k : Fin (a + b)) :
    CliffordAlgebra (cliffordSignForm K a b) :=
  CliffordAlgebra.ι (cliffordSignForm K a b) (Pi.single k 1)

theorem cliffordUnit_mul_self (K : Type*) [CommRing K] (a b : ℕ) (k : Fin (a + b)) :
    cliffordUnit K a b k * cliffordUnit K a b k = algebraMap K _ (cliffordSign K a b k) := by
  rw [cliffordUnit, CliffordAlgebra.ι_sq_scalar, cliffordSignForm_single]

theorem cliffordUnit_mul_swap (K : Type*) [CommRing K] (a b : ℕ)
    {i j : Fin (a + b)} (hij : i ≠ j) :
    cliffordUnit K a b i * cliffordUnit K a b j =
      (-1 : K) • (cliffordUnit K a b j * cliffordUnit K a b i) := by
  have hswap := CliffordAlgebra.ι_mul_ι_add_swap (Pi.single i (1 : K)) (Pi.single j (1 : K))
    (Q := cliffordSignForm K a b)
  rw [cliffordSignForm_polar_single a b hij, map_zero] at hswap
  simp only [cliffordUnit, neg_one_smul]
  exact eq_neg_of_add_eq_zero_left hswap

private lemma anticommuting_linear_sq {K A : Type*} [CommRing K] [Ring A] [Algebra K A] :
    ∀ {n : ℕ} (s : Fin n → K) (u : Fin n → A),
      (∀ k : Fin n, u k * u k = algebraMap K A (s k)) →
      (∀ i j : Fin n, i ≠ j → u i * u j + u j * u i = 0) →
      ∀ v : Fin n → K,
        (∑ k : Fin n, v k • u k) * (∑ k : Fin n, v k • u k) =
          algebraMap K A (∑ k : Fin n, s k * v k ^ 2)
  | 0, _, _, _, _, _ => by simp
  | n + 1, s, u, hsq, hanti, v => by
    conv_lhs => rw [Fin.sum_univ_castSucc]
    set S : A := ∑ j : Fin n, v j.castSucc • u j.castSucc
    set x : A := v (Fin.last n) • u (Fin.last n)
    have hS := anticommuting_linear_sq (fun j ↦ s j.castSucc) (fun j ↦ u j.castSucc)
      (fun j ↦ hsq j.castSucc)
      (fun i j hij ↦ hanti i.castSucc j.castSucc (fun h ↦ hij (Fin.castSucc_injective n h)))
      (fun j ↦ v j.castSucc)
    have hcross : S * x + x * S = 0 := by
      simp only [S, x, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_comm (v (Fin.last n)) (v j.castSucc), ← smul_add,
        hanti j.castSucc (Fin.last n) (Fin.castSucc_ne_last j), smul_zero]
    have hx : x * x = algebraMap K A (s (Fin.last n) * v (Fin.last n) ^ 2) := by
      simp only [x, smul_mul_assoc, mul_smul_comm, smul_smul, hsq (Fin.last n),
        Algebra.algebraMap_eq_smul_one]
      congr 1; ring
    calc (S + x) * (S + x) = S * S + (S * x + x * S) + x * x := by
          rw [add_mul, mul_add, mul_add]; abel
      _ = algebraMap K A ((∑ k : Fin n, s k.castSucc * v k.castSucc ^ 2) +
            s (Fin.last n) * v (Fin.last n) ^ 2) := by
            rw [hS, hcross, add_zero, hx, ← map_add]
      _ = algebraMap K A (∑ k : Fin (n + 1), s k * v k ^ 2) :=
            congrArg (algebraMap K A) (Fin.sum_univ_castSucc fun k ↦ s k * v k ^ 2).symm

/-- Forward `K`-algebra homomorphism from `CliffordAlgebra (cliffordSignForm K a b)` to
`ModelHypercomplex K (a + b) (-1) (by ring) (cliffordSign K a b)`. -/
noncomputable def cliffordToModel (K : Type*) [CommRing K] (a b : ℕ) :
    CliffordAlgebra (cliffordSignForm K a b) →ₐ[K]
      ModelHypercomplex K (a + b) (-1) (by ring) (cliffordSign K a b) :=
  CliffordAlgebra.lift (cliffordSignForm K a b)
    ⟨{ toFun := fun v ↦
          ∑ k : Fin (a + b), v k • ModelHypercomplex.basisVec (unitIndex (a + b) k)
       map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
       map_smul' := fun _ _ ↦ by
         simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, Finset.smul_sum] },
     fun v ↦ by
       dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
       have hanti : ∀ i j : Fin (a + b), i ≠ j →
           (ModelHypercomplex.basisVec (unitIndex (a + b) i) :
             ModelHypercomplex K (a + b) (-1) (by ring) (cliffordSign K a b)) *
             ModelHypercomplex.basisVec (unitIndex (a + b) j) +
             ModelHypercomplex.basisVec (unitIndex (a + b) j) *
             ModelHypercomplex.basisVec (unitIndex (a + b) i) = 0 := fun i j hij ↦ by
         have hc := ModelHypercomplex.basisVec_u_comm
           (lam := (-1 : K)) (hlam := by ring) (sqSign := cliffordSign K a b) i j hij
         simp only [neg_one_smul] at hc; rw [hc, neg_add_cancel]
       rw [anticommuting_linear_sq (cliffordSign K a b)
         (fun k ↦ ModelHypercomplex.basisVec (unitIndex (a + b) k))
         (fun k ↦ ModelHypercomplex.basisVec_u_sq k) hanti v]
       simp [cliffordSignForm, QuadraticMap.weightedSumSquares_apply, sq, mul_comm]⟩

@[simp]
theorem cliffordToModel_ι (K : Type*) [CommRing K] (a b : ℕ) (v : Fin (a + b) → K) :
    cliffordToModel K a b (CliffordAlgebra.ι (cliffordSignForm K a b) v) =
      ∑ k : Fin (a + b), v k • ModelHypercomplex.basisVec (unitIndex (a + b) k) :=
  CliffordAlgebra.lift_ι_apply _ _ v

@[simp]
theorem cliffordToModel_cliffordUnit (K : Type*) [CommRing K] (a b : ℕ) (k : Fin (a + b)) :
    cliffordToModel K a b (cliffordUnit K a b k) =
      ModelHypercomplex.basisVec (unitIndex (a + b) k) := by
  rw [cliffordUnit, cliffordToModel_ι, Finset.sum_eq_single k]
  · simp
  · intro r _ hrk; simp [Pi.single_eq_of_ne hrk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Inverse `K`-algebra homomorphism from
`ModelHypercomplex K (a + b) (-1) (by ring) (cliffordSign K a b)` to
`CliffordAlgebra (cliffordSignForm K a b)`. -/
noncomputable def modelToClifford (K : Type*) [CommRing K] (a b : ℕ) :
    ModelHypercomplex K (a + b) (-1) (by ring) (cliffordSign K a b) →ₐ[K]
      CliffordAlgebra (cliffordSignForm K a b) :=
  let stdM := ModelHypercomplex.stdBasis K (a + b) (-1) (by ring) (cliffordSign K a b)
  let f := stdM.constr K fun p ↦ binaryProd (cliffordUnit K a b) p
  have hf_apply : ∀ p, f (stdM p) = binaryProd (cliffordUnit K a b) p := stdM.constr_basis K _
  have h1 : f 1 = 1 := by
    have h0 : (1 : ModelHypercomplex K (a + b) (-1) (by ring) (cliffordSign K a b)) = stdM 0 := by
      rw [ModelHypercomplex.stdBasis_apply]
      rfl
    rw [h0, hf_apply 0, binaryProd_zero]
  { toFun := f, map_one' := h1, map_zero' := f.map_zero, map_add' := f.map_add,
    commutes' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, f.map_smul, h1],
    map_mul' := fun x y ↦ by
      rw [← stdM.linearCombination_repr x, ← stdM.linearCombination_repr y]
      refine Finsupp.induction (stdM.repr x) (by simp) fun p c fx _ _ hfx ↦ ?_
      rw [map_add, Finsupp.linearCombination_single, add_mul, map_add f, map_add f, add_mul, hfx]
      congr 1
      refine Finsupp.induction (stdM.repr y) (by simp) fun q d fy _ _ hfy ↦ ?_
      rw [map_add, Finsupp.linearCombination_single, mul_add, map_add f, map_add f, mul_add, hfy]
      congr 1
      have hmulM : stdM p * stdM q =
          hypercomplexMult (-1 : K) (cliffordSign K a b) p q • stdM (bitXor (a + b) p q) := by
        simp only [stdM, ModelHypercomplex.stdBasis_apply]
        exact ModelHypercomplex.basisVec_mul_basisVec
          (lam := (-1 : K)) (hlam := by ring) (sqSign := cliffordSign K a b) p q
      have hmulCl := binaryProd_mul_binaryProd (cliffordUnit_mul_self K a b)
        (fun i j hij ↦ cliffordUnit_mul_swap K a b hij) p q
      simp only [smul_mul_assoc, mul_smul_comm, f.map_smul, hmulM, hf_apply, hmulCl] }

theorem modelToClifford_stdBasis (K : Type*) [CommRing K] (a b : ℕ) (p : Fin (2 ^ (a + b))) :
    modelToClifford K a b
        (ModelHypercomplex.stdBasis K (a + b) (-1) (by ring) (cliffordSign K a b) p) =
      binaryProd (cliffordUnit K a b) p :=
  (ModelHypercomplex.stdBasis K (a + b) (-1) (by ring) (cliffordSign K a b)).constr_basis K _ p

private lemma map_list_ofFn_prod {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) :
    ∀ {n : ℕ} (f : Fin n → A), φ (List.ofFn f).prod = (List.ofFn fun k ↦ φ (f k)).prod
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.ofFn_succ' f, List.ofFn_succ' (fun k ↦ φ (f k)), List.concat_eq_append,
      List.concat_eq_append, List.prod_append, List.prod_append, List.prod_singleton,
      List.prod_singleton, map_mul, map_list_ofFn_prod φ (fun j : Fin n ↦ f j.castSucc)]

private lemma map_binaryProd {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) {n : ℕ}
    (u : Fin n → A) (p : Fin (2 ^ n)) :
    φ (binaryProd u p) = binaryProd (fun k ↦ φ (u k)) p := by
  rw [binaryProd_def, binaryProd_def, map_list_ofFn_prod]; simp [map_pow]

/-- Canonical `K`-algebra isomorphism between `CliffordAlgebra (cliffordSignForm K a b)` and
`ModelHypercomplex K (a + b) (-1) (by ring) (cliffordSign K a b)`. -/
noncomputable def cliffordEquivModel (K : Type*) [CommRing K] (a b : ℕ) :
    CliffordAlgebra (cliffordSignForm K a b) ≃ₐ[K]
      ModelHypercomplex K (a + b) (-1) (by ring) (cliffordSign K a b) :=
  AlgEquiv.ofAlgHom (cliffordToModel K a b) (modelToClifford K a b)
    (by
      let stdM := ModelHypercomplex.stdBasis K (a + b) (-1) (by ring) (cliffordSign K a b)
      apply AlgHom.ext; intro x; rw [← stdM.linearCombination_repr x]
      refine Finsupp.induction (stdM.repr x) (by simp) fun p c fx _ _ hfx ↦ ?_
      simp only [map_add, Finsupp.linearCombination_single, map_smul, hfx]
      congr 2; dsimp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, stdM]
      rw [modelToClifford_stdBasis, ← AlgHom.coe_toRingHom, map_binaryProd]
      simp only [AlgHom.coe_toRingHom, cliffordToModel_cliffordUnit,
        ModelHypercomplex.stdBasis_apply]
      exact (ModelHypercomplex.basisVec_eq_binaryProd (lam := (-1 : K)) (hlam := by ring)
        (sqSign := cliffordSign K a b) p.1 p rfl).symm)
    (by
      apply CliffordAlgebra.hom_ext; apply LinearMap.ext; intro v
      have hv : v = ∑ k : Fin (a + b), v k • Pi.single k 1 := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      simp only [AlgHom.coe_comp, AlgHom.toLinearMap_apply, LinearMap.coe_comp,
        Function.comp_apply, AlgHom.id_apply, cliffordToModel_ι, map_sum, map_smul]
      conv_rhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul]; congr 1
      have hunit : (ModelHypercomplex.basisVec (unitIndex (a + b) k) :
          ModelHypercomplex K (a + b) (-1) (by ring) (cliffordSign K a b)) =
          ModelHypercomplex.stdBasis K (a + b) (-1) (by ring) (cliffordSign K a b)
            (unitIndex (a + b) k) := by
        rw [ModelHypercomplex.stdBasis_apply]
      rw [hunit, modelToClifford_stdBasis, binaryProd_unitIndex, cliffordUnit])

/-- Standard `2 ^ (a + b)`-element `K`-basis of `CliffordAlgebra (cliffordSignForm K a b)`. -/
noncomputable def cliffordStdBasis (K : Type*) [CommRing K] (a b : ℕ) :
    Module.Basis (Fin (2 ^ (a + b))) K (CliffordAlgebra (cliffordSignForm K a b)) :=
  (ModelHypercomplex.stdBasis K (a + b) (-1) (by ring) (cliffordSign K a b)).map
    (cliffordEquivModel K a b).symm.toLinearEquiv

@[simp]
theorem cliffordStdBasis_apply (K : Type*) [CommRing K] (a b : ℕ) (p : Fin (2 ^ (a + b))) :
    cliffordStdBasis K a b p = binaryProd (cliffordUnit K a b) p :=
  modelToClifford_stdBasis K a b p

/-- Hypercomplex algebra structure (`λ = -1`, signature `(a, b)`) on
`CliffordAlgebra (cliffordSignForm K a b)`. -/
noncomputable def cliffordHypercomplexBasis (K : Type*) [CommRing K] (a b : ℕ) :
    HypercomplexBasis K (CliffordAlgebra (cliffordSignForm K a b)) (a + b) where
  u := cliffordUnit K a b
  lam := -1
  sqSign := cliffordSign K a b
  sqSign_mem := cliffordSign_mem_negOne_zero_one a b
  u_sq := cliffordUnit_mul_self K a b
  u_comm := fun _ _ hij ↦ cliffordUnit_mul_swap K a b hij
  stdBasis := cliffordStdBasis K a b
  stdBasis_eq := cliffordStdBasis_apply K a b

end CliffordHypercomplex

section Proposition16

private theorem isDiagBasis_map_algEquiv {ι K A B : Type*} [CommRing K] [Ring A] [Algebra K A]
    [Ring B] [Algebra K B] (e : A ≃ₐ[K] B) {b : Module.Basis ι K B} (hb : IsDiagBasis b) :
    IsDiagBasis (b.map e.symm.toLinearEquiv) := by
  intro α β
  simp only [Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, ← map_mul, hb α β]
  split_ifs <;> simp

private theorem isDiagBasis_singleton {K : Type*} [CommRing K] (ι : Type*) [Unique ι] :
    IsDiagBasis (Module.Basis.singleton ι K) := by
  intro α β; have hab : α = β := Subsingleton.elim α β; subst hab; simp

private theorem isDiagBasis_pi_basisFun {ι K : Type*} [Finite ι] [CommRing K] :
    IsDiagBasis (Pi.basisFun K ι) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro α β; ext r; simp only [Pi.basisFun_apply, Pi.mul_apply]
  by_cases hab : α = β
  · subst hab
    simp only [↓reduceIte, Pi.single_apply]
    by_cases h : r = α <;> simp [h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab, Pi.zero_apply]
    by_cases hra : r = α
    · subst hra; simp [Pi.single_eq_of_ne hab]
    · simp [Pi.single_eq_of_ne hra]

/-- Explicit `ℝ`-algebra isomorphism `CliffordAlgebra (cliffordSignForm ℝ 0 0) ≃ₐ[ℝ] ℝ`. -/
noncomputable def cliffordRealZeroZeroEquiv :
    CliffordAlgebra (cliffordSignForm ℝ 0 0) ≃ₐ[ℝ] ℝ :=
  AlgEquiv.ofAlgHom
    (CliffordAlgebra.lift (cliffordSignForm ℝ 0 0)
      ⟨0, fun v ↦ by have hv : v = 0 := funext fun i ↦ Fin.elim0 i; subst hv; simp⟩)
    (Algebra.ofId ℝ (CliffordAlgebra (cliffordSignForm ℝ 0 0)))
    (by apply AlgHom.ext; intro r; simp)
    (by
      apply CliffordAlgebra.hom_ext; apply LinearMap.ext; intro v
      have hv : v = 0 := funext fun i ↦ Fin.elim0 i; subst hv; simp)

/-- Explicit `ℂ`-algebra isomorphism `CliffordAlgebra (cliffordSignForm ℂ 0 0) ≃ₐ[ℂ] ℂ`. -/
noncomputable def cliffordComplexZeroZeroEquiv :
    CliffordAlgebra (cliffordSignForm ℂ 0 0) ≃ₐ[ℂ] ℂ :=
  AlgEquiv.ofAlgHom
    (CliffordAlgebra.lift (cliffordSignForm ℂ 0 0)
      ⟨0, fun v ↦ by have hv : v = 0 := funext fun i ↦ Fin.elim0 i; subst hv; simp⟩)
    (Algebra.ofId ℂ (CliffordAlgebra (cliffordSignForm ℂ 0 0)))
    (by apply AlgHom.ext; intro z; simp)
    (by
      apply CliffordAlgebra.hom_ext; apply LinearMap.ext; intro v
      have hv : v = 0 := funext fun i ↦ Fin.elim0 i; subst hv; simp)

/-- Auxiliary `K`-algebra isomorphism `CliffordAlgebra (cliffordSignForm K a b) ≃ₐ[K]
(Fin (2 ^ (a + b)) → K)` when `a + b = 1` and `c ^ 2 = cliffordSign K a b 0`. -/
noncomputable def cliffordOneSignEquivPi (K : Type*) [Field K] [Invertible (2 : K)]
    (a b : ℕ) (hab : a + b = 1) (c : K) (hc : c ^ 2 = cliffordSign K a b ⟨0, by omega⟩) :
    CliffordAlgebra (cliffordSignForm K a b) ≃ₐ[K] (Fin (2 ^ (a + b)) → K) :=
  let eIdx : Fin (2 ^ (a + b)) ≃ Fin 2 := finCongr (by rw [hab]; norm_num)
  let u : Fin 2 → K := ![c, -c]
  have hu_sq' : u * u = cliffordSign K a b ⟨0, by omega⟩ • 1 := by
    ext i; fin_cases i <;> simp [u, ← sq, hc]
  let toPi : CliffordAlgebra (cliffordSignForm K a b) →ₐ[K] (Fin 2 → K) :=
    CliffordAlgebra.lift (cliffordSignForm K a b)
      ⟨{ toFun := fun v ↦ v ⟨0, by omega⟩ • u
         map_add' := fun _ _ ↦ by simp [add_smul]
         map_smul' := fun _ _ ↦ by simp [mul_smul] },
       fun v ↦ by
         have hform : cliffordSignForm K a b v =
             cliffordSign K a b ⟨0, by omega⟩ * v ⟨0, by omega⟩ ^ 2 := by
           simp only [cliffordSignForm, QuadraticMap.weightedSumSquares_apply]
           rw [Finset.sum_eq_single ⟨0, by omega⟩]
           · simp [sq]
           · intro r _ hr; exfalso; apply hr; ext; have := r.2; omega
           · intro h0; exact False.elim (h0 (Finset.mem_univ _))
         calc (v ⟨0, by omega⟩ • u) * (v ⟨0, by omega⟩ • u)
             = (v ⟨0, by omega⟩ ^ 2) • (u * u) := by
                 rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq]
           _ = algebraMap K (Fin 2 → K) (cliffordSignForm K a b v) := by
                 rw [hu_sq', hform, smul_smul, Algebra.algebraMap_eq_smul_one, mul_comm]⟩
  let gen : CliffordAlgebra (cliffordSignForm K a b) := cliffordUnit K a b ⟨0, by omega⟩
  have hgen_sq : gen * gen = algebraMap K _ (c ^ 2) := by rw [cliffordUnit_mul_self, hc]
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hc
    rcases cliffordSign_mem_negOne_one (K := K) a b ⟨0, by omega⟩ with hs | hs <;>
      rw [hs] at hc <;> simp at hc
  let fromPi : (Fin 2 → K) →ₐ[K] CliffordAlgebra (cliffordSignForm K a b) :=
    { toFun := fun w ↦ (⅟(2 : K) * (w 0 + w 1)) • 1 + (⅟(2 : K) * (w 0 - w 1) * c⁻¹) • gen
      map_one' := by
        rw [Pi.one_apply, Pi.one_apply, sub_self, mul_zero, zero_mul, zero_smul, add_zero,
          ← two_mul, ← mul_assoc, invOf_mul_self, one_mul, one_smul]
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; module
      map_mul' := fun w₁ w₂ ↦ by
        have h2inv : ⅟(2 : K) * ⅟(2 : K) * (2 : K) = ⅟(2 : K) := by
          rw [mul_assoc, invOf_mul_self, mul_one]
        have hcinv : c⁻¹ * c⁻¹ * c ^ 2 = 1 := by
          rw [sq, mul_assoc, ← mul_assoc c⁻¹ c c, inv_mul_cancel₀ hc0, one_mul, inv_mul_cancel₀ hc0]
        set a₁ := ⅟(2 : K) * (w₁ 0 + w₁ 1)
        set b₁ := ⅟(2 : K) * (w₁ 0 - w₁ 1) * c⁻¹
        set a₂ := ⅟(2 : K) * (w₂ 0 + w₂ 1)
        set b₂ := ⅟(2 : K) * (w₂ 0 - w₂ 1) * c⁻¹
        have hmul_expand : (a₁ • (1 : CliffordAlgebra (cliffordSignForm K a b)) + b₁ • gen) *
              (a₂ • 1 + b₂ • gen) =
            (a₁ * a₂ + b₁ * b₂ * c ^ 2) • 1 + (a₁ * b₂ + b₁ * a₂) • gen := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
            hgen_sq, Algebra.algebraMap_eq_smul_one]
          module
        change ((⅟(2 : K) * (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1)) • 1 +
            (⅟(2 : K) * (w₁ 0 * w₂ 0 - w₁ 1 * w₂ 1) * c⁻¹) • gen) =
          (a₁ • (1 : CliffordAlgebra (cliffordSignForm K a b)) + b₁ • gen) * (a₂ • 1 + b₂ • gen)
        rw [hmul_expand]
        congr 1
        · congr 1
          calc ⅟(2 : K) * (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1)
              = (⅟(2 : K) * ⅟(2 : K) * (2 : K)) * (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) := by rw [h2inv]
            _ = a₁ * a₂ + b₁ * b₂ * c ^ 2 := by
                dsimp [a₁, b₁, a₂, b₂]
                calc (⅟(2 : K) * ⅟(2 : K) * 2) * (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1)
                    = (⅟(2 : K) * (w₁ 0 + w₁ 1)) * (⅟(2 : K) * (w₂ 0 + w₂ 1)) +
                        ((⅟(2 : K) * (w₁ 0 - w₁ 1)) * (⅟(2 : K) * (w₂ 0 - w₂ 1))) *
                          (c⁻¹ * c⁻¹ * c ^ 2) := by
                        rw [hcinv]; ring
                  _ = _ := by ring
        · congr 1
          calc ⅟(2 : K) * (w₁ 0 * w₂ 0 - w₁ 1 * w₂ 1) * c⁻¹
              = (⅟(2 : K) * ⅟(2 : K) * (2 : K)) * (w₁ 0 * w₂ 0 - w₁ 1 * w₂ 1) * c⁻¹ := by
                rw [h2inv]
            _ = a₁ * b₂ + b₁ * a₂ := by dsimp [a₁, b₁, a₂, b₂]; ring
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
          mul_one, sub_self, mul_zero, zero_mul, zero_smul, add_zero, ← two_mul, ← mul_assoc,
          invOf_mul_self, one_mul] }
  have e2 : CliffordAlgebra (cliffordSignForm K a b) ≃ₐ[K] (Fin 2 → K) :=
    AlgEquiv.ofAlgHom toPi fromPi
      (by
        apply AlgHom.ext; intro w
        have hto_gen : toPi gen = u := by
          simp only [gen, cliffordUnit, toPi, CliffordAlgebra.lift_ι_apply, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.single_eq_same, one_smul]
        dsimp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, fromPi, AlgHom.coe_mk,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        simp only [map_add, map_smul, map_one, hto_gen]
        ext i; fin_cases i
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
          have hu0 : u ⟨0, by omega⟩ = c := rfl
          rw [hu0, mul_assoc (⅟(2 : K) * (w 0 - w 1)) c⁻¹ c, inv_mul_cancel₀ hc0, mul_one,
            ← mul_add, add_add_sub_cancel, ← two_mul, ← mul_assoc, invOf_mul_self, one_mul]
          rfl
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
          have hu1 : u ⟨1, by omega⟩ = -c := rfl
          rw [hu1, mul_neg, mul_assoc (⅟(2 : K) * (w 0 - w 1)) c⁻¹ c, inv_mul_cancel₀ hc0,
            mul_one]
          calc ⅟(2 : K) * (w 0 + w 1) + -(⅟(2 : K) * (w 0 - w 1))
              = (⅟(2 : K) * (2 : K)) * w 1 := by ring
            _ = w 1 := by rw [invOf_mul_self, one_mul])
      (by
        apply CliffordAlgebra.hom_ext; apply LinearMap.ext; intro v
        have hv : v = v ⟨0, by omega⟩ • Pi.single ⟨0, by omega⟩ 1 := by
          ext r; have hr : r = ⟨0, by omega⟩ := by ext; have := r.2; omega
          subst hr; simp
        have hfrom_u : fromPi u = gen := by
          dsimp only [fromPi, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, add_neg_cancel, mul_zero,
            zero_smul, zero_add, sub_neg_eq_add, ← two_mul, ← mul_assoc, invOf_mul_self, one_mul]
          rw [mul_inv_cancel₀ hc0, one_smul]
        simp only [AlgHom.coe_comp, AlgHom.toLinearMap_apply, LinearMap.coe_comp,
          Function.comp_apply, AlgHom.id_apply]
        conv_rhs => rw [hv, map_smul]
        have hto_v : toPi (CliffordAlgebra.ι (cliffordSignForm K a b) v) = v ⟨0, by omega⟩ • u :=
          CliffordAlgebra.lift_ι_apply _ _ v
        rw [hto_v, map_smul, hfrom_u]; rfl)
  e2.trans (AlgEquiv.piCongrLeft' K (fun _ ↦ K) eIdx.symm)

/-- Explicit `ℝ`-algebra isomorphism between `CliffordAlgebra (cliffordSignForm ℝ 1 0)` and the
hyperbolic numbers `Multicomplex.multiperplex ℝ 2`. -/
noncomputable def cliffordRealOneZeroEquiv :
    CliffordAlgebra (cliffordSignForm ℝ 1 0) ≃ₐ[ℝ] Multicomplex.multiperplex ℝ 2 :=
  (cliffordOneSignEquivPi ℝ 1 0 rfl 1 (by simp)).trans (Multicomplex.multiperplexEquivPi ℝ 1).symm

/-- Explicit `ℂ`-algebra isomorphism between `CliffordAlgebra (cliffordSignForm ℂ 1 0)` and the
bicomplex numbers `Multicomplex ℝ 2`. -/
noncomputable def cliffordComplexOneZeroEquiv :
    CliffordAlgebra (cliffordSignForm ℂ 1 0) ≃ₐ[ℂ] Multicomplex ℝ 2 :=
  (cliffordOneSignEquivPi ℂ 1 0 rfl 1 (by simp)).trans (Multicomplex.canonComplexEquiv 1).symm

/-- Explicit `ℝ`-algebra isomorphism
`CliffordAlgebra (cliffordSignForm ℂ 1 0) ≃ₐ[ℝ] Multicomplex ℝ 2` obtained by restricting scalars
of `cliffordComplexOneZeroEquiv`. -/
noncomputable def cliffordComplexOneZeroRealEquiv :
    CliffordAlgebra (cliffordSignForm ℂ 1 0) ≃ₐ[ℝ] Multicomplex ℝ 2 :=
  cliffordComplexOneZeroEquiv.restrictScalars ℝ

/-- Explicit `ℂ`-algebra isomorphism between `CliffordAlgebra (cliffordSignForm ℂ 0 1)` and the
bicomplex numbers `Multicomplex ℝ 2`. -/
noncomputable def cliffordComplexZeroOneEquiv :
    CliffordAlgebra (cliffordSignForm ℂ 0 1) ≃ₐ[ℂ] Multicomplex ℝ 2 :=
  (cliffordOneSignEquivPi ℂ 0 1 rfl Complex.I (by simp)).trans
    (Multicomplex.canonComplexEquiv 1).symm

/-- Explicit `ℝ`-algebra isomorphism
`CliffordAlgebra (cliffordSignForm ℂ 0 1) ≃ₐ[ℝ] Multicomplex ℝ 2` obtained by restricting scalars
of `cliffordComplexZeroOneEquiv`. -/
noncomputable def cliffordComplexZeroOneRealEquiv :
    CliffordAlgebra (cliffordSignForm ℂ 0 1) ≃ₐ[ℝ] Multicomplex ℝ 2 :=
  cliffordComplexZeroOneEquiv.restrictScalars ℝ

private theorem clifford_not_hasDiagBasis_of_two_le {K : Type*} [Field K] [CharZero K]
    {a b : ℕ} (hab : 2 ≤ a + b)
    (bDiag : Module.Basis (Fin (2 ^ (a + b))) K (CliffordAlgebra (cliffordSignForm K a b)))
    (hbDiag : IsDiagBasis bDiag) : False := by
  let h := cliffordHypercomplexBasis K a b
  let i₀ : Fin (a + b) := ⟨0, by omega⟩; let i₁ : Fin (a + b) := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  have hi_lt : i₀ < i₁ := Nat.zero_lt_one
  have hsymm := (xor_diagBasis_conditions_of_one h.hasMultIndex_xor hbDiag h.stdBasis_zero
    0 (unitIndex (a + b) i₀) (unitIndex (a + b) i₁)).2.2.2.1
  have hprod0 : ∀ x y : Fin (a + b), x ≠ y →
      (∏ k : Fin (a + b),
        if (bin (a + b) (unitIndex (a + b) x) k).1 = 1 ∧
           (bin (a + b) (unitIndex (a + b) y) k).1 = 1
        then cliffordSign K a b k else 1) = 1 := fun x y hxy ↦
    Finset.prod_eq_one fun k _ ↦ ite_eq_right_iff.mpr fun ⟨hkx, hky⟩ ↦ by
      simp only [bin_unitIndex] at hkx hky
      have hkx' : k = x := by by_contra hne; simp [Pi.single_eq_of_ne hne] at hkx
      have hky' : k = y := by by_contra hne; simp [Pi.single_eq_of_ne hne] at hky
      exact False.elim (hxy (hkx'.symm.trans hky'))
  have hinv_pair : ∀ x y : Fin (a + b), x ≠ y →
      inversionCount (a + b) (unitIndex (a + b) x) (unitIndex (a + b) y) =
        if y < x then 1 else 0 := fun x y _ ↦ by
    rw [inversionCount_def, Finset.card_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · by_cases hyx : y < x <;> simp [hyx]
      · intro s _ hsy
        simp [Pi.single_eq_of_ne hsy]
      · intro hy
        exact False.elim (hy (Finset.mem_univ y))
    · intro r _ hrx
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [Pi.single_eq_of_ne hrx]
    · intro hx
      exact False.elim (hx (Finset.mem_univ x))
  have hspq : hypercomplexMult (-1 : K) (cliffordSign K a b)
      (unitIndex (a + b) i₀) (unitIndex (a + b) i₁) = 1 := by
    rw [hypercomplexMult_def, hprod0 i₀ i₁ hi, hinv_pair i₀ i₁ hi,
      ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt_of_gt hi_lt) h))]; simp
  have hsqp : hypercomplexMult (-1 : K) (cliffordSign K a b)
      (unitIndex (a + b) i₁) (unitIndex (a + b) i₀) = -1 := by
    rw [hypercomplexMult_def, hprod0 i₁ i₀ hi.symm, hinv_pair i₁ i₀ hi.symm,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi_lt))]; simp
  change hypercomplexMult (-1 : K) (cliffordSign K a b) _ _ =
    hypercomplexMult (-1 : K) (cliffordSign K a b) _ _ at hsymm
  rw [hspq, hsqp] at hsymm; norm_num at hsymm

/-- Among real Clifford algebras `CliffordAlgebra (cliffordSignForm ℝ a b)`, a multiplicative
diagonal basis exists if and only if `(a, b) = (0, 0)` or `(a, b) = (1, 0)`. -/
theorem real_clifford_hasDiagBasis_iff (a b : ℕ) :
    (∃ bDiag : Module.Basis (Fin (2 ^ (a + b))) ℝ (CliffordAlgebra (cliffordSignForm ℝ a b)),
      IsDiagBasis bDiag) ↔ (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) := by
  constructor
  · rintro ⟨bDiag, hbDiag⟩
    by_cases hab : 2 ≤ a + b
    · exact False.elim (clifford_not_hasDiagBasis_of_two_le hab bDiag hbDiag)
    · rcases (by omega : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) with
        h00 | h10 | ⟨rfl, rfl⟩
      · exact Or.inl h00
      · exact Or.inr h10
      · exfalso
        let h := cliffordHypercomplexBasis ℝ 0 1
        obtain ⟨x, _, _, hxsq, _⟩ :=
          (xor_diagBasis_conditions_of_one h.hasMultIndex_xor hbDiag h.stdBasis_zero
            0 (unitIndex 1 0) 0).2.2.2.2.2.2 (by decide)
        have hspp : hypercomplexMult (-1 : ℝ) (cliffordSign ℝ 0 1)
            (unitIndex 1 0) (unitIndex 1 0) = -1 := by
          have hcard : inversionCount 1 (unitIndex 1 0) (unitIndex 1 0) = 0 := by
            rw [inversionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            rintro ⟨k, l⟩ _ ⟨hlk, _, _⟩
            exact absurd (Subsingleton.elim k l ▸ hlk) (lt_irrefl _)
          rw [hypercomplexMult_def, hcard]
          simp
        change x ^ 2 = hypercomplexMult (-1 : ℝ) (cliffordSign ℝ 0 1) _ _ at hxsq
        rw [hspp] at hxsq; nlinarith [sq_nonneg x]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have : Unique (Fin (2 ^ (0 + 0))) :=
        ⟨⟨0⟩, fun x ↦ Fin.ext (by have := x.2; norm_num at this; omega)⟩
      exact ⟨(Module.Basis.singleton (Fin (2 ^ (0 + 0))) ℝ).map
        cliffordRealZeroZeroEquiv.symm.toLinearEquiv,
        isDiagBasis_map_algEquiv cliffordRealZeroZeroEquiv (isDiagBasis_singleton _)⟩
    · exact ⟨(Pi.basisFun ℝ (Fin (2 ^ (1 + 0)))).map
        (cliffordOneSignEquivPi ℝ 1 0 rfl 1 (by simp)).symm.toLinearEquiv,
        isDiagBasis_map_algEquiv (cliffordOneSignEquivPi ℝ 1 0 rfl 1 (by simp))
          isDiagBasis_pi_basisFun⟩

/-- Among complex Clifford algebras `CliffordAlgebra (cliffordSignForm ℂ a b)`, a multiplicative
diagonal basis exists if and only if `(a, b) = (0, 0)`, `(a, b) = (1, 0)`, or `(a, b) = (0, 1)`. -/
theorem complex_clifford_hasDiagBasis_iff (a b : ℕ) :
    (∃ bDiag : Module.Basis (Fin (2 ^ (a + b))) ℂ (CliffordAlgebra (cliffordSignForm ℂ a b)),
      IsDiagBasis bDiag) ↔ (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  constructor
  · rintro ⟨bDiag, hbDiag⟩
    by_cases hab : 2 ≤ a + b
    · exact False.elim (clifford_not_hasDiagBasis_of_two_le hab bDiag hbDiag)
    · omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have : Unique (Fin (2 ^ (0 + 0))) :=
        ⟨⟨0⟩, fun x ↦ Fin.ext (by have := x.2; norm_num at this; omega)⟩
      exact ⟨(Module.Basis.singleton (Fin (2 ^ (0 + 0))) ℂ).map
        cliffordComplexZeroZeroEquiv.symm.toLinearEquiv,
        isDiagBasis_map_algEquiv cliffordComplexZeroZeroEquiv (isDiagBasis_singleton _)⟩
    · exact ⟨(Pi.basisFun ℂ (Fin (2 ^ (1 + 0)))).map
        (cliffordOneSignEquivPi ℂ 1 0 rfl 1 (by simp)).symm.toLinearEquiv,
        isDiagBasis_map_algEquiv (cliffordOneSignEquivPi ℂ 1 0 rfl 1 (by simp))
          isDiagBasis_pi_basisFun⟩
    · exact ⟨(Pi.basisFun ℂ (Fin (2 ^ (0 + 1)))).map
        (cliffordOneSignEquivPi ℂ 0 1 rfl Complex.I (by simp)).symm.toLinearEquiv,
        isDiagBasis_map_algEquiv (cliffordOneSignEquivPi ℂ 0 1 rfl Complex.I (by simp))
          isDiagBasis_pi_basisFun⟩

end Proposition16

end Papers.arxiv_2509_23369
