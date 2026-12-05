
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akanksha, Anuj Kumar Bhagat, Ritumoni
   Sarma, "$(\Theta, \Delta_\Theta, \mathbf{a})$-cyclic codes over $\mathbb{F}_q^l$ and their
   applications in the construction of quantum codes", arXiv:2501.01708,
   https://arxiv.org/abs/2501.01708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01708.ProductSkewDerivations
public import Papers.arxiv_2501_01708.SkewConstacyclicField
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.LinearAlgebra.Pi

/-!
# $(\Theta, \Delta_{\Theta, \mathbf{s}}, \mathbf{a})$-Cyclic Codes over
  $\mathcal{R} = \mathbb{F}_q^l$

Formalization of Subsection 4.2 of Akanksha, Bhagat, and Sarma (`arXiv:2501.01708v1`):

1. $(\Theta, \Delta_{\Theta,\mathbf{s}}, \mathbf{a})$-cyclic codes over
   $\mathcal{R} = \mathrm{Fin}\, l \to F$ (`IsSkewConstacyclic` at `R = Fin l → F`),
   the isomorphism `wordToOreQuot` ($\eta$), shift intertwining (Proposition 4.7), and the left
   `OreExtension`-submodule characterization (Theorem 4.8).
2. Componentwise projection maps $\pi_i$, $\widetilde{\pi}_i$ (`coordProj`, `codewordProj`),
   direct-sum decomposition $\mathcal{C} = \bigoplus_{i=1}^l \mathbf{e}_i \mathcal{C}_i$
   (`decompSubmodule`, `code_eq_iSup_decomp`) together with its Euclidean dual
   $\mathcal{C}^\perp = \bigoplus_{i=1}^l \mathbf{e}_i \mathcal{C}_i^\perp$.
3. Theorem 4.10 (`\label{main theorem}`): $\mathcal{C}$ is $(\Theta, \Delta_{\Theta, \mathbf{s}},
   \mathbf{a})$-cyclic over $\mathcal{R}$ if and only if each $\mathcal{C}_i$ is
   $(\theta_i, \delta_{\theta_i, s_i}, a_i)$-cyclic over $F$.
4. Theorem 4.11: existence of component generator polynomials $g_1(x), \dots, g_l(x)$ such that
   $\bar{g}(x) = \sum \mathbf{e}_i g_i(x)$ generates $\mathcal{C}$, right-divides $x^n - \mathbf{a}$
   in $\mathcal{R}[x;\Theta,\Delta_{\Theta,\mathbf{s}}]$, and for finite fields
   $|\mathcal{C}| = |F|^{nl - \sum \deg g_i}$ (and `finrank F C = n * l - ∑ i, (g i).natDegree`).
5. Remark 4.12: mixed prime-power product ring $\mathcal{R} = \prod_{i=1}^t F_i$ extension of
   componentwise cyclicity and generator-tuple decomposition (`mixedProdCodeDecomp`).
-/

@[expose] public section

namespace Papers.arxiv_2501_01708

open TauCeti TauCeti.OreExtension

section ProductRingDecomposition

/-- The `i`-th standard basis idempotent `e_i : Fin l → F` with `e_i i = 1` and
`e_i j = 0` (`j ≠ i`). -/
def stdIdemp {F : Type*} [Zero F] [One F] {l : ℕ} (i : Fin l) : Fin l → F :=
  Pi.single i 1

/-- Componentwise projection `π̃_i : (Fin n → (Fin l → F)) →ₗ[F] (Fin n → F)` sending
`(c₀, …, c_{n-1})` to `(c₀ i, …, c_{n-1} i)`. -/
def codewordProj (F : Type*) [CommRing F] (n l : ℕ) (i : Fin l) :
    (Fin n → (Fin l → F)) →ₗ[F] (Fin n → F) where
  toFun c j := c j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Embedding `e_i • _ : (Fin n → F) →ₗ[F] (Fin n → (Fin l → F))` placing a word over `F` into
the `i`-th product coordinate. -/
def codewordIncl (F : Type*) [CommRing F] (n l : ℕ) (i : Fin l) :
    (Fin n → F) →ₗ[F] (Fin n → (Fin l → F)) where
  toFun v j := Pi.single i (v j)
  map_add' u v := funext fun j ↦ by simp [Pi.single_add]
  map_smul' a v := funext fun j ↦ by
    change Pi.single i (a * v j) = a • Pi.single i (v j)
    rw [← smul_eq_mul, Pi.single_smul]

@[simp]
theorem codewordProj_codewordIncl_same {F : Type*} [CommRing F] {n l : ℕ} (i : Fin l)
    (v : Fin n → F) :
    codewordProj F n l i (codewordIncl F n l i v) = v := by
  ext j
  simp [codewordProj, codewordIncl]

@[simp]
theorem codewordProj_codewordIncl_ne {F : Type*} [CommRing F] {n l : ℕ} {i k : Fin l}
    (hik : k ≠ i) (v : Fin n → F) :
    codewordProj F n l k (codewordIncl F n l i v) = 0 := by
  ext j
  simp [codewordProj, codewordIncl, Pi.single_eq_of_ne hik]

theorem sum_codewordIncl_codewordProj {F : Type*} [CommRing F] {n l : ℕ}
    (c : Fin n → (Fin l → F)) :
    ∑ i : Fin l, codewordIncl F n l i (codewordProj F n l i c) = c := by
  ext j k
  simp [codewordIncl, codewordProj, Finset.sum_apply]

/-- For an `(Fin l → F)`-submodule `C ≤ (Fin n → (Fin l → F))`, its `i`-th component code
`C_i = π̃_i(C) : LinearCode F (Fin n)`. -/
def prodComponentCode {F : Type*} [CommRing F] {n l : ℕ}
    (C : LinearCode (Fin l → F) (Fin n)) (i : Fin l) : LinearCode F (Fin n) :=
  (C.restrictScalars F).map (codewordProj F n l i)

@[simp]
theorem mem_prodComponentCode {F : Type*} [CommRing F] {n l : ℕ}
    (C : LinearCode (Fin l → F) (Fin n)) (i : Fin l) (v : Fin n → F) :
    v ∈ prodComponentCode C i ↔ ∃ c ∈ C, (fun j ↦ c j i) = v := by
  simp [prodComponentCode, codewordProj]

theorem codewordIncl_mem_of_mem_prodComponentCode {F : Type*} [CommRing F] {n l : ℕ}
    {C : LinearCode (Fin l → F) (Fin n)} {i : Fin l} {v : Fin n → F}
    (hv : v ∈ prodComponentCode C i) :
    codewordIncl F n l i v ∈ C := by
  obtain ⟨c, hc, rfl⟩ := (mem_prodComponentCode C i v).mp hv
  have heq : codewordIncl F n l i (fun j ↦ c j i) = stdIdemp (F := F) i • c := by
    ext j k
    by_cases hk : k = i
    · subst hk; simp [codewordIncl, stdIdemp]
    · simp [codewordIncl, stdIdemp, Pi.single_eq_of_ne hk]
  rw [heq]
  exact C.smul_mem (stdIdemp i) hc

/-- Decomposition `C = ⨁_{i=1}^l e_i C_i` characterizing membership in `C` coordinatewise. -/
theorem mem_iff_forall_codewordProj_mem {F : Type*} [CommRing F] {n l : ℕ}
    (C : LinearCode (Fin l → F) (Fin n)) (c : Fin n → (Fin l → F)) :
    c ∈ C ↔ ∀ i : Fin l, codewordProj F n l i c ∈ prodComponentCode C i := by
  constructor
  · intro hc i
    exact (mem_prodComponentCode C i _).mpr ⟨c, hc, rfl⟩
  · intro hi
    rw [← sum_codewordIncl_codewordProj c]
    exact Submodule.sum_mem C fun i _ ↦ codewordIncl_mem_of_mem_prodComponentCode (hi i)

/-- Constructing a product linear code over `Fin l → F` from `l` component linear codes
`C_i : LinearCode F (Fin n)`, namely `⨁_{i=1}^l e_i C_i`. -/
def prodCodeOfComponents {F : Type*} [CommRing F] {n l : ℕ}
    (Cs : Fin l → LinearCode F (Fin n)) : LinearCode (Fin l → F) (Fin n) where
  carrier := { c : Fin n → (Fin l → F) | ∀ i : Fin l, (fun j ↦ c j i) ∈ Cs i }
  zero_mem' i := (Cs i).zero_mem
  add_mem' ha hb i := (Cs i).add_mem (ha i) (hb i)
  smul_mem' r c hc i := by
    have heq : (fun j ↦ (r • c) j i) = r i • (fun j ↦ c j i) := by
      ext j; simp [smul_eq_mul]
    rw [heq]
    exact (Cs i).smul_mem (r i) (hc i)

@[simp]
theorem mem_prodCodeOfComponents {F : Type*} [CommRing F] {n l : ℕ}
    (Cs : Fin l → LinearCode F (Fin n)) (c : Fin n → (Fin l → F)) :
    c ∈ prodCodeOfComponents Cs ↔ ∀ i : Fin l, (fun j ↦ c j i) ∈ Cs i :=
  Iff.rfl

@[simp]
theorem prodComponentCode_prodCodeOfComponents {F : Type*} [CommRing F] {n l : ℕ}
    (Cs : Fin l → LinearCode F (Fin n)) (i : Fin l) :
    prodComponentCode (prodCodeOfComponents Cs) i = Cs i := by
  ext v
  rw [mem_prodComponentCode]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact hc i
  · intro hv
    refine ⟨codewordIncl F n l i v, fun k ↦ ?_, codewordProj_codewordIncl_same i v⟩
    by_cases hki : k = i
    · subst hki; simpa [codewordIncl] using hv
    · have hz : (fun j ↦ codewordIncl F n l i v j k) = 0 := by
        ext j; simp [codewordIncl, Pi.single_eq_of_ne hki]
      rw [hz]
      exact (Cs k).zero_mem

theorem eq_prodCodeOfComponents {F : Type*} [CommRing F] {n l : ℕ}
    (C : LinearCode (Fin l → F) (Fin n)) :
    C = prodCodeOfComponents (prodComponentCode C) := by
  ext c
  rw [mem_iff_forall_codewordProj_mem, mem_prodCodeOfComponents]
  rfl

/-- Direct-sum decomposition of Euclidean dual over `R = Fin l → F`:
`C.euclideanDual = ⨁_{i=1}^l e_i (C_i).euclideanDual`. -/
theorem euclideanDual_prodCodeOfComponents {F : Type*} [CommRing F] {n l : ℕ}
    (Cs : Fin l → LinearCode F (Fin n)) :
    Submodule.euclideanDual (prodCodeOfComponents Cs) =
      prodCodeOfComponents (fun i ↦ Submodule.euclideanDual (Cs i)) := by
  ext d
  rw [Submodule.mem_euclideanDual, mem_prodCodeOfComponents]
  constructor
  · intro hd i
    rw [Submodule.mem_euclideanDual]
    intro x hx
    have hin : codewordIncl F n l i x ∈ prodCodeOfComponents Cs := by
      intro k
      by_cases hki : k = i
      · subst hki; simpa [codewordIncl] using hx
      · have hz : (fun j ↦ codewordIncl F n l i x j k) = 0 := by
          ext j; simp [codewordIncl, Pi.single_eq_of_ne hki]
        rw [hz]
        exact (Cs k).zero_mem
    have hdot := congrFun (hd (codewordIncl F n l i x) hin) i
    simpa [dotProduct, codewordIncl] using hdot
  · intro hd c hc
    ext i
    have hdot := Submodule.mem_euclideanDual.mp (hd i) (fun j ↦ c j i) (hc i)
    simpa [dotProduct] using hdot

theorem prodCodeOfComponents_le_iff {F : Type*} [CommRing F] {n l : ℕ}
    (As Bs : Fin l → LinearCode F (Fin n)) :
    prodCodeOfComponents As ≤ prodCodeOfComponents Bs ↔ ∀ i : Fin l, As i ≤ Bs i := by
  constructor
  · intro h i v hv
    have hin : codewordIncl F n l i v ∈ prodCodeOfComponents As := fun k ↦ by
      by_cases hki : k = i
      · subst hki; simpa [codewordIncl] using hv
      · have hz : (fun j ↦ codewordIncl F n l i v j k) = 0 := by
          ext j; simp [codewordIncl, Pi.single_eq_of_ne hki]
        rw [hz]
        exact (As k).zero_mem
    have hsub := h hin i
    simpa [codewordIncl] using hsub
  · intro h c hc i
    exact h i (hc i)

/-- `F`-linear equivalence between `prodCodeOfComponents Cs` (viewed over `F`) and the dependent
product `∀ i : Fin l, Cs i`. -/
def prodCodeOfComponentsEquivPi {F : Type*} [CommRing F] {n l : ℕ}
    (Cs : Fin l → LinearCode F (Fin n)) :
    ((prodCodeOfComponents Cs).restrictScalars F) ≃ₗ[F] (∀ i : Fin l, Cs i) where
  toFun c i := ⟨fun j ↦ c.1 j i, (mem_prodCodeOfComponents Cs c.1).mp c.2 i⟩
  invFun f := ⟨fun j i ↦ (f i).1 j, (mem_prodCodeOfComponents Cs _).mpr fun i ↦ (f i).2⟩
  left_inv c := by ext j i; rfl
  right_inv f := by ext i j; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dimension formula `dim_F C = ∑ i, dim_F C_i` for `C ≤ (Fin n → (Fin l → F))`. -/
theorem finrank_prodCodeOfComponents {F : Type*} [Field F] {n l : ℕ}
    (Cs : Fin l → LinearCode F (Fin n)) :
    Module.finrank F ((prodCodeOfComponents Cs).restrictScalars F) =
      ∑ i : Fin l, Module.finrank F (Cs i) := by
  rw [(prodCodeOfComponentsEquivPi Cs).finrank_eq, Module.finrank_pi_fintype]

theorem finrank_code_eq_sum_prodComponentCode {F : Type*} [Field F] {n l : ℕ}
    (C : LinearCode (Fin l → F) (Fin n)) :
    Module.finrank F (C.restrictScalars F) =
      ∑ i : Fin l, Module.finrank F (prodComponentCode C i) := by
  conv_lhs => rw [eq_prodCodeOfComponents C]
  exact finrank_prodCodeOfComponents (prodComponentCode C)

end ProductRingDecomposition

/-! ### Subsection 4.2: Product $(\Theta, \Delta_{\Theta,\mathbf{s}}, \mathbf{a})$-Cyclic Codes -/

section ProductCyclic

/-- Note Proposition 4.7 (`\label{equivalent criterion for theta delta codes over R}`) and
Theorem 4.8 (`\label{left-submodule R}`) follow from `wordToOreQuot_pseudoLinearTransform`,
`isSkewConstacyclic_iff_X_smul_mem`, and `isSkewConstacyclic_iff_leftSubmodule` applied to
`R = Fin l → F`. Here we record the concrete `R`-instantiations matching the paper's statements
explicitly. -/
theorem prod_isSkewConstacyclic_iff_leftSubmodule {l n : ℕ} [NeZero n] {k F : Type*}
    [CommRing k] [CommRing F] [Algebra k F] [Nontrivial F]
    (Θ : (Fin l → F) ≃ₐ[k] (Fin l → F)) (s a : Fin l → F) [NeZero l]
    (C : LinearCode (Fin l → F) (Fin n)) :
    IsSkewConstacyclic (prodInnerSigmaDeriv Θ s) a C ↔
      ∃ M : Submodule (OreExtension (Θ : (Fin l → F) →ₐ[k] (Fin l → F))
          (prodInnerSigmaDeriv Θ s))
          (OreModBinomial (Θ : (Fin l → F) →ₐ[k] (Fin l → F))
            (prodInnerSigmaDeriv Θ s) n a),
        (M : Set (OreModBinomial (Θ : (Fin l → F) →ₐ[k] (Fin l → F))
            (prodInnerSigmaDeriv Θ s) n a)) =
          (C.map (wordToOreQuot (Θ : (Fin l → F) →ₐ[k] (Fin l → F))
            (prodInnerSigmaDeriv Θ s) (n := n) a :
            (Fin n → (Fin l → F)) →ₗ[Fin l → F]
              OreModBinomial (Θ : (Fin l → F) →ₐ[k] (Fin l → F))
                (prodInnerSigmaDeriv Θ s) n a) :
            Set (OreModBinomial (Θ : (Fin l → F) →ₐ[k] (Fin l → F))
              (prodInnerSigmaDeriv Θ s) n a)) :=
  isSkewConstacyclic_iff_leftSubmodule (prodInnerSigmaDeriv Θ s) a C

/-- Componentwise projection of `T_{Θ, Δ_{Θ,s}, M_a}(c)` when `Θ = θ₁ × ⋯ × θ_l` equals
`T_{θ_i, δ_{θ_i, s_i}, M_{a_i}}(π̃_i(c))`. -/
theorem codewordProj_pseudoLinearTransform_prodAlgEquiv {l n : ℕ} {k F : Type*}
    [CommRing k] [CommRing F] [Algebra k F]
    (θ : Fin l → (F ≃ₐ[k] F)) (s a : Fin l → F)
    (c : Fin n → (Fin l → F)) (i : Fin l) :
    codewordProj F n l i
        (pseudoLinearTransform (prodInnerSigmaDeriv (prodAlgEquiv θ) s)
          (companionMatrix n a) c) =
      pseudoLinearTransform (innerSigmaDeriv (θ i : F →ₐ[k] F) (s i))
        (companionMatrix n (a i)) (codewordProj F n l i c) := by
  ext j
  change (∑ x : Fin n, prodAlgEquiv θ (c x) * companionMatrix n a x j +
      prodInnerSigmaDeriv (prodAlgEquiv θ) s (c j)) i =
    ∑ x : Fin n, θ i (c x i) * companionMatrix n (a i) x j +
      innerSigmaDeriv (θ i : F →ₐ[k] F) (s i) (c j i)
  rw [Pi.add_apply, Finset.sum_apply]
  have hsum : (∑ x : Fin n, (prodAlgEquiv θ (c x) * companionMatrix n a x j) i) =
      ∑ x : Fin n, θ i (c x i) * companionMatrix n (a i) x j := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Pi.mul_apply, prodAlgEquiv_apply, companionMatrix_apply]
    split_ifs <;> simp
  rw [hsum, prodInnerSigmaDeriv_prodAlgEquiv_apply]

/-- Theorem 4.10 (`\label{main theorem}`): a linear code `C = ⨁_{i=1}^l e_i C_i` of length `n`
over `R = Fin l → F` is `(Θ, Δ_{Θ, s}, a)`-cyclic (where `Θ = θ₁ × ⋯ × θ_l`) if and only if
each component code `C_i` is `(θ_i, δ_{θ_i, s_i}, a_i)`-cyclic over `F`. -/
theorem isSkewConstacyclic_prod_iff {l n : ℕ} {k F : Type*} [CommRing k] [CommRing F]
    [Algebra k F] (θ : Fin l → (F ≃ₐ[k] F)) (s a : Fin l → F)
    (C : LinearCode (Fin l → F) (Fin n)) :
    IsSkewConstacyclic (prodInnerSigmaDeriv (prodAlgEquiv θ) s) a C ↔
      ∀ i : Fin l, IsSkewConstacyclic (innerSigmaDeriv (θ i : F →ₐ[k] F) (s i))
        (a i) (prodComponentCode C i) := by
  constructor
  · intro hC i v hv
    obtain ⟨c, hc, rfl⟩ := (mem_prodComponentCode C i v).mp hv
    have hc' := hC c hc
    have hmem := (mem_iff_forall_codewordProj_mem C _).mp hc' i
    rwa [codewordProj_pseudoLinearTransform_prodAlgEquiv] at hmem
  · intro hi c hc
    rw [mem_iff_forall_codewordProj_mem]
    intro i
    rw [codewordProj_pseudoLinearTransform_prodAlgEquiv]
    exact hi i _ ((mem_iff_forall_codewordProj_mem C c).mp hc i)

/-- Componentwise evaluation ring homomorphism `OreExtension Θ Δ →+* OreExtension θ_i δ_i`
for `Θ = prodAlgEquiv θ` and `Δ = prodInnerSigmaDeriv Θ s`. -/
noncomputable def projComponentOre {l : ℕ} {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
    (θ : Fin l → (F ≃ₐ[k] F)) (s : Fin l → F) (i : Fin l) :
    OreExtension (prodAlgEquiv θ : (Fin l → F) →ₐ[k] (Fin l → F))
      (prodInnerSigmaDeriv (prodAlgEquiv θ) s) →+*
      OreExtension (θ i : F →ₐ[k] F) (innerSigmaDeriv (θ i : F →ₐ[k] F) (s i)) :=
  OreExtension.lift
    (CRingHom.comp (Pi.evalRingHom (fun _ ↦ F) i))
    X
    (fun r ↦ by
      simp only [RingHom.coe_comp, Function.comp_apply, Pi.evalRingHom_apply,
        CRingHom_eq_C, prodInnerSigmaDeriv_prodAlgEquiv_apply]
      change X * C (r i) = C (θ i (r i)) * X + C (innerSigmaDeriv (θ i : F →ₐ[k] F) (s i) (r i))
      exact X_mul_C (r i))

@[simp]
theorem coeff_projComponentOre {l : ℕ} {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
    (θ : Fin l → (F ≃ₐ[k] F)) (s : Fin l → F) (i : Fin l)
    (p : OreExtension (prodAlgEquiv θ : (Fin l → F) →ₐ[k] (Fin l → F))
      (prodInnerSigmaDeriv (prodAlgEquiv θ) s)) (m : ℕ) :
    coeff (projComponentOre θ s i p) m = coeff p m i := by
  induction p using OreExtension.induction_on with
  | zero => simp
  | add d a q _ _ ih =>
    have hterm : projComponentOre θ s i (monomial d a) = monomial d (a i) := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, projComponentOre, lift_C, lift_X,
        RingHom.coe_comp, Function.comp_apply, Pi.evalRingHom_apply, CRingHom_eq_C,
        C_mul_X_pow_eq_monomial]
    rw [map_add, coeff_add, coeff_add, Pi.add_apply, ih, hterm, coeff_monomial, coeff_monomial]
    split_ifs <;> rfl

/-- Assembly map `(∀ i, OreExtension (θ i) (δ_{θ_i, s_i})) → OreExtension Θ Δ` putting
`∑ i, e_i * g_i(X)` into a single product skew polynomial. -/
noncomputable def assembleProdOre {l : ℕ} {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
    (θ : Fin l → (F ≃ₐ[k] F)) (s : Fin l → F)
    (gs : ∀ i : Fin l, OreExtension (θ i : F →ₐ[k] F)
      (innerSigmaDeriv (θ i : F →ₐ[k] F) (s i))) :
    OreExtension (prodAlgEquiv θ : (Fin l → F) →ₐ[k] (Fin l → F))
      (prodInnerSigmaDeriv (prodAlgEquiv θ) s) :=
  ⟨∑ i : Fin l, (gs i).toFinsupp.mapRange (fun a ↦ Pi.single i a) (Pi.single_zero i)⟩

@[simp]
theorem coeff_assembleProdOre {l : ℕ} {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
    (θ : Fin l → (F ≃ₐ[k] F)) (s : Fin l → F)
    (gs : ∀ i : Fin l, OreExtension (θ i : F →ₐ[k] F)
      (innerSigmaDeriv (θ i : F →ₐ[k] F) (s i))) (m : ℕ) (i : Fin l) :
    coeff (assembleProdOre θ s gs) m i = coeff (gs i) m := by
  rw [assembleProdOre, coeff_def]
  have hsum : ∀ (S : Finset (Fin l)) (f : Fin l → (ℕ →₀ (Fin l → F))),
      (∑ j ∈ S, f j) m i = ∑ j ∈ S, f j m i := by
    intro S f
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.sum_cons]
      change (f a + ∑ j ∈ s, f j) m i = _
      rw [Finsupp.coe_add, Pi.add_apply, Pi.add_apply, Finset.sum_cons, ih]
  rw [hsum, Finset.sum_eq_single i]
  · simp [coeff_def]
  · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · intro hm; exact absurd (Finset.mem_univ i) hm

@[simp]
theorem projComponentOre_assembleProdOre {l : ℕ} {k F : Type*} [CommRing k] [CommRing F]
    [Algebra k F] (θ : Fin l → (F ≃ₐ[k] F)) (s : Fin l → F)
    (gs : ∀ i : Fin l, OreExtension (θ i : F →ₐ[k] F)
      (innerSigmaDeriv (θ i : F →ₐ[k] F) (s i))) (i : Fin l) :
    projComponentOre θ s i (assembleProdOre θ s gs) = gs i := by
  ext m
  rw [coeff_projComponentOre, coeff_assembleProdOre]

theorem assembleProdOre_projComponentOre {l : ℕ} {k F : Type*} [CommRing k] [CommRing F]
    [Algebra k F] (θ : Fin l → (F ≃ₐ[k] F)) (s : Fin l → F)
    (p : OreExtension (prodAlgEquiv θ : (Fin l → F) →ₐ[k] (Fin l → F))
      (prodInnerSigmaDeriv (prodAlgEquiv θ) s)) :
    assembleProdOre θ s (fun i ↦ projComponentOre θ s i p) = p := by
  ext m i
  rw [coeff_assembleProdOre, coeff_projComponentOre]

@[simp]
theorem assembleProdOre_mul {l : ℕ} {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
    (θ : Fin l → (F ≃ₐ[k] F)) (s : Fin l → F)
    (fs gs : ∀ i : Fin l, OreExtension (θ i : F →ₐ[k] F)
      (innerSigmaDeriv (θ i : F →ₐ[k] F) (s i))) :
    assembleProdOre θ s (fun i ↦ fs i * gs i) =
      assembleProdOre θ s fs * assembleProdOre θ s gs := by
  have h1 := assembleProdOre_projComponentOre θ s
    (assembleProdOre θ s fs * assembleProdOre θ s gs)
  have heq : (fun i : Fin l ↦
      projComponentOre θ s i (assembleProdOre θ s fs * assembleProdOre θ s gs)) =
      fun i : Fin l ↦ fs i * gs i := funext fun i ↦ by
    rw [map_mul, projComponentOre_assembleProdOre, projComponentOre_assembleProdOre]
  rw [heq] at h1
  exact h1

@[simp]
theorem assembleProdOre_X_pow_sub_C {l n : ℕ} {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
    (θ : Fin l → (F ≃ₐ[k] F)) (s a : Fin l → F) :
    assembleProdOre θ s (fun i ↦ X ^ n - OreExtension.C (a i)) = X ^ n - OreExtension.C a := by
  ext m i
  rw [coeff_assembleProdOre]
  rw [coeff_sub, coeff_sub (p := (X ^ n : OreExtension (prodAlgEquiv θ : (Fin l → F) →ₐ[k]
    (Fin l → F)) (prodInnerSigmaDeriv (prodAlgEquiv θ) s))), Pi.sub_apply]
  simp only [X_pow_eq_monomial, ← monomial_zero_left, coeff_monomial]
  by_cases hnm : n = m <;> by_cases h0m : 0 = m <;> simp [hnm, h0m]

/-- Theorem 4.11: over a finite field `F`, any `(Θ, Δ_{Θ,s}, a)`-cyclic code `C` of length `n ≥ 1`
over `R = Fin l → F` (`Θ = prodAlgEquiv θ`, `1 ≤ l`) is generated as a left
`R[X; Θ, Δ_{Θ, s}]`-submodule by `gBar = assembleProdOre θ s g` where each `g i` is the unique
monic generator polynomial of `C_i` right-dividing `X^n - C (a i)`, `gBar` right-divides
`X^n - C a` in `R[X; Θ, Δ_{Θ, s}]`, `dim_F C = n * l - ∑ i, (g i).natDegree`, and
`|C| = |F| ^ (n * l - ∑ i, (g i).natDegree)`. -/
theorem prod_skewConstacyclic_generator_and_card {l n : ℕ} [NeZero l] [NeZero n]
    {k F : Type*} [CommRing k] [Field F] [Algebra k F]
    (θ : Fin l → (F ≃ₐ[k] F)) (s a : Fin l → F)
    (C : LinearCode (Fin l → F) (Fin n))
    (hC : IsSkewConstacyclic (prodInnerSigmaDeriv (prodAlgEquiv θ) s) a C) :
    ∃ (g : ∀ i : Fin l, OreExtension (θ i : F →ₐ[k] F)
        (innerSigmaDeriv (θ i : F →ₐ[k] F) (s i))),
      (∀ i, (g i).Monic) ∧
      (∀ i, prodComponentCode C i =
        skewConstacyclicCodeOfGen (θ i : F →ₐ[k] F)
          (innerSigmaDeriv (θ i : F →ₐ[k] F) (s i)) (a i) (g i)) ∧
      C = skewConstacyclicCodeOfGen
        (prodAlgEquiv θ : (Fin l → F) →ₐ[k] (Fin l → F))
        (prodInnerSigmaDeriv (prodAlgEquiv θ) s) a (assembleProdOre θ s g) ∧
      OreExtension.RightDvd (assembleProdOre θ s g) (X ^ n - OreExtension.C a) ∧
      Module.finrank F (C.restrictScalars F) = n * l - ∑ i : Fin l, (g i).natDegree ∧
      Nat.card C = Nat.card F ^ (n * l - ∑ i : Fin l, (g i).natDegree) := by
  have hcomp := (isSkewConstacyclic_prod_iff θ s a C).mp hC
  have hgen : ∀ i : Fin l, ∃ g_i : OreExtension (θ i : F →ₐ[k] F)
      (innerSigmaDeriv (θ i : F →ₐ[k] F) (s i)),
      g_i.Monic ∧ OreExtension.RightDvd g_i (X ^ n - OreExtension.C (a i)) ∧
        prodComponentCode C i = skewConstacyclicCodeOfGen (θ i : F →ₐ[k] F)
          (innerSigmaDeriv (θ i : F →ₐ[k] F) (s i)) (a i) g_i := fun i ↦
    let ⟨g_i, hgi, _⟩ :=
      existsUnique_monic_generator_skewConstacyclic
        (innerSigmaDeriv (θ i : F →ₐ[k] F) (s i)) (a i) (prodComponentCode C i) (hcomp i)
    ⟨g_i, hgi⟩
  choose g hg_mon hg_dvd hg_eq using hgen
  let gBar := assembleProdOre θ s g
  have hq_exists : ∀ i : Fin l, ∃ q_i, X ^ n - OreExtension.C (a i) = q_i * g i :=
    fun i ↦ hg_dvd i
  choose q hq using hq_exists
  have hgBar_dvd : OreExtension.RightDvd gBar (X ^ n - OreExtension.C a) := by
    refine ⟨assembleProdOre θ s q, ?_⟩
    rw [← assembleProdOre_mul, ← assembleProdOre_X_pow_sub_C]
    congr 1; ext i m; rw [hq i]
  have hC_eq : C = skewConstacyclicCodeOfGen
      (prodAlgEquiv θ : (Fin l → F) →ₐ[k] (Fin l → F))
      (prodInnerSigmaDeriv (prodAlgEquiv θ) s) a gBar := by
    ext c
    rw [mem_skewConstacyclicCodeOfGen_iff_rightDvd hgBar_dvd]
    rw [mem_iff_forall_codewordProj_mem]
    have hcomp_iff : (∀ i : Fin l, codewordProj F n l i c ∈ prodComponentCode C i) ↔
        ∀ i : Fin l, OreExtension.RightDvd (g i) (wordToOre (θ := (θ i : F →ₐ[k] F))
          (δ := innerSigmaDeriv (θ i : F →ₐ[k] F) (s i)) (codewordProj F n l i c)) := by
      refine forall_congr' fun i ↦ ?_
      rw [hg_eq i, mem_skewConstacyclicCodeOfGen_iff_rightDvd (hg_dvd i)]
    change (∀ i : Fin l, codewordProj F n l i c ∈ prodComponentCode C i) ↔
      OreExtension.RightDvd gBar (wordToOre c)
    rw [hcomp_iff]
    constructor
    · intro hd
      have hqs : ∀ i : Fin l, ∃ s_i, wordToOre (θ := (θ i : F →ₐ[k] F))
          (δ := innerSigmaDeriv (θ i : F →ₐ[k] F) (s i)) (codewordProj F n l i c) =
          s_i * g i := fun i ↦ hd i
      choose sq hsq using hqs
      refine ⟨assembleProdOre θ s sq, ?_⟩
      rw [← assembleProdOre_mul]
      ext m i
      rw [coeff_wordToOre, coeff_assembleProdOre, ← hsq i, coeff_wordToOre]
      split_ifs <;> rfl
    · rintro ⟨u, hu⟩ i
      refine ⟨projComponentOre θ s i u, ?_⟩
      have heq := congrArg (projComponentOre θ s i) hu
      rw [map_mul, projComponentOre_assembleProdOre] at heq
      rw [← heq]
      ext m
      rw [coeff_projComponentOre, coeff_wordToOre, coeff_wordToOre]
      split_ifs <;> rfl
  have hdeg_le : ∀ i : Fin l, (g i).natDegree ≤ n := fun i ↦ by
    have hm_ne : (X (σ := (θ i : F →ₐ[k] F))
        (δ := innerSigmaDeriv (θ i : F →ₐ[k] F) (s i)) ^ n - OreExtension.C (a i)) ≠ 0 :=
      (monic_X_pow_sub_C' (NeZero.pos n) (a i)).ne_zero
    have := (hg_dvd i).natDegree_le hm_ne
    rwa [natDegree_X_pow_sub_C' (NeZero.pos n)] at this
  have hdim : Module.finrank F (C.restrictScalars F) = n * l - ∑ i : Fin l, (g i).natDegree := by
    rw [finrank_code_eq_sum_prodComponentCode]
    have hfin : ∀ i : Fin l, Module.finrank F (prodComponentCode C i) = n - (g i).natDegree :=
      fun i ↦ by
        rw [hg_eq i]
        exact finrank_skewConstacyclicCodeOfGen (hg_mon i) (hg_dvd i)
    simp_rw [hfin]
    have hsum_add : (∑ i : Fin l, (n - (g i).natDegree)) + ∑ i : Fin l, (g i).natDegree =
        ∑ _i : Fin l, n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hdeg_le i)
    have hconst : ∑ _i : Fin l, n = n * l := by simp [mul_comm]
    omega
  have hcard : Nat.card C = Nat.card F ^ (n * l - ∑ i : Fin l, (g i).natDegree) := by
    change Nat.card (C.restrictScalars F) = _
    rw [Module.natCard_eq_pow_finrank (K := F) (V := C.restrictScalars F), hdim]
  exact ⟨g, hg_mon, hg_eq, hC_eq, hgBar_dvd, hdim, hcard⟩

end ProductCyclic

section MixedProductRemark

/-- Helper converting a ring endomorphism `f : R →+* R` to a `ℤ`-algebra endomorphism
`R →ₐ[ℤ] R`. -/
def ringHomToIntAlgHom {R : Type*} [Ring R] (f : R →+* R) : R →ₐ[ℤ] R :=
  { f with commutes' := fun n ↦ by simp }

/-- Remark 4.12: for a mixed product ring `∀ i : Fin t, F i` of distinct finite fields `F i`
(possibly of different characteristics) and automorphisms `θ i : F i ≃+* F i`, every
`(∀ i, F i)`-linear code `C ≤ (Fin n → (∀ i, F i))` is `(Θ, Δ_{Θ, s}, a)`-cyclic (where
`Θ = ∏ θ_i`) if and only if each component code `C_i` is `(θ_i, δ_{θ_i, s_i}, a_i)`-cyclic
over `F i`, with component monic right-divisor generator polynomials `g_i` and cardinality
`|C| = ∏ i, |F i| ^ (n - (g i).natDegree)`. -/
theorem mixedProd_isSkewConstacyclic_decomp {t n : ℕ} [NeZero n]
    (F : Fin t → Type*) [∀ i, Field (F i)]
    (θ : ∀ i : Fin t, F i ≃+* F i) (s a : ∀ i : Fin t, F i)
    (C : LinearCode (∀ i : Fin t, F i) (Fin n)) :
    let R := ∀ i : Fin t, F i
    let Θ : R →ₐ[ℤ] R := ringHomToIntAlgHom
      { toFun := fun r i ↦ θ i (r i)
        map_one' := funext fun i ↦ map_one (θ i)
        map_mul' := fun r₁ r₂ ↦ funext fun i ↦ map_mul (θ i) (r₁ i) (r₂ i)
        map_zero' := funext fun i ↦ map_zero (θ i)
        map_add' := fun r₁ r₂ ↦ funext fun i ↦ map_add (θ i) (r₁ i) (r₂ i) }
    let Δ : SigmaDerivation Θ := innerSigmaDeriv Θ s
    let proj : ∀ i : Fin t, (Fin n → R) →+ (Fin n → F i) := fun i ↦
      { toFun := fun c j ↦ c j i
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    let C_i : ∀ i : Fin t, LinearCode (F i) (Fin n) := fun i ↦
      { carrier := { v : Fin n → F i | ∃ c ∈ C, proj i c = v }
        zero_mem' := ⟨0, C.zero_mem, rfl⟩
        add_mem' := fun ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ ↦
          ⟨c₁ + c₂, C.add_mem hc₁ hc₂, by rw [map_add, h₁, h₂]⟩
        smul_mem' := fun r v ⟨c, hc, h⟩ ↦ by
          classical
          let rvec : R := fun k ↦ if hki : k = i then hki ▸ r else 0
          refine ⟨rvec • c, C.smul_mem rvec hc, ?_⟩
          ext j
          have h1 : proj i (rvec • c) j = r * proj i c j := by
            change rvec i * c j i = r * c j i
            simp [rvec]
          rw [h1, h]
          rfl }
    (IsSkewConstacyclic Δ a C ↔
      ∀ i : Fin t, IsSkewConstacyclic
        (innerSigmaDeriv (ringHomToIntAlgHom (θ i : F i →+* F i)) (s i))
        (a i) (C_i i)) ∧
    (IsSkewConstacyclic Δ a C →
      ∃ g : ∀ i : Fin t, OreExtension (ringHomToIntAlgHom (θ i : F i →+* F i))
          (innerSigmaDeriv (ringHomToIntAlgHom (θ i : F i →+* F i)) (s i)),
        (∀ i, (g i).Monic ∧ OreExtension.RightDvd (g i) (X ^ n - OreExtension.C (a i)) ∧
          C_i i = skewConstacyclicCodeOfGen (ringHomToIntAlgHom (θ i : F i →+* F i))
            (innerSigmaDeriv (ringHomToIntAlgHom (θ i : F i →+* F i)) (s i)) (a i) (g i)) ∧
        Nat.card C = ∏ i : Fin t, Nat.card (F i) ^ (n - (g i).natDegree)) := by
  intro R Θ Δ proj C_i
  have hincl : ∀ i : Fin t, ∀ v : Fin n → F i, v ∈ C_i i →
      (fun j k ↦ if hki : k = i then hki ▸ v j else 0) ∈ C := by
    rintro i v ⟨c, hc, rfl⟩
    classical
    let e_i : R := fun k ↦ if k = i then 1 else 0
    have heq : (fun j k ↦ if hki : k = i then hki ▸ proj i c j else 0) = e_i • c := by
      ext j k
      change (if hki : k = i then hki ▸ c j i else 0) = e_i k * c j k
      by_cases hki : k = i
      · subst hki; simp [e_i]
      · simp [e_i, hki]
    rw [heq]
    exact C.smul_mem e_i hc
  have hmem : ∀ c : Fin n → R, c ∈ C ↔ ∀ i : Fin t, proj i c ∈ C_i i := by
    intro c
    constructor
    · intro hc i; exact ⟨c, hc, rfl⟩
    · intro hi
      classical
      have hsum : ∑ i : Fin t, (fun j k ↦ if hki : k = i then hki ▸ proj i c j else 0) = c := by
        ext j k
        simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single k]
        · simp [proj]
        · intro b _ hb; simp [Ne.symm hb]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [← hsum]
      exact Submodule.sum_mem C fun i _ ↦ hincl i (proj i c) (hi i)
  have hproj_shift : ∀ (c : Fin n → R) (i : Fin t),
      proj i (pseudoLinearTransform Δ (companionMatrix n a) c) =
        pseudoLinearTransform (innerSigmaDeriv (ringHomToIntAlgHom (θ i : F i →+* F i)) (s i))
          (companionMatrix n (a i)) (proj i c) := by
    intro c i
    ext j
    change (∑ x : Fin n, Θ (c x) * companionMatrix n a x j + Δ (c j)) i =
      ∑ x : Fin n, θ i (c x i) * companionMatrix n (a i) x j +
        innerSigmaDeriv (ringHomToIntAlgHom (θ i : F i →+* F i)) (s i) (c j i)
    rw [Pi.add_apply, Finset.sum_apply]
    have hsum : (∑ x : Fin n, (Θ (c x) * companionMatrix n a x j) i) =
        ∑ x : Fin n, θ i (c x i) * companionMatrix n (a i) x j := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change θ i (c x i) * companionMatrix n a x j i = θ i (c x i) * companionMatrix n (a i) x j
      simp only [companionMatrix_apply]
      split_ifs <;> simp
    have hΔ : Δ (c j) i =
        innerSigmaDeriv (ringHomToIntAlgHom (θ i : F i →+* F i)) (s i) (c j i) := by
      dsimp only [Δ]
      rw [innerSigmaDeriv_apply, innerSigmaDeriv_apply]
      rfl
    rw [hsum, hΔ]
  have hiff : IsSkewConstacyclic Δ a C ↔
      ∀ i : Fin t, IsSkewConstacyclic
        (innerSigmaDeriv (ringHomToIntAlgHom (θ i : F i →+* F i)) (s i))
        (a i) (C_i i) := by
    constructor
    · intro hC i v hv
      obtain ⟨c, hc, rfl⟩ := hv
      have hmem' := (hmem _).mp (hC c hc) i
      rwa [hproj_shift] at hmem'
    · intro hi c hc
      rw [hmem]
      intro i
      rw [hproj_shift]
      exact hi i _ ⟨c, hc, rfl⟩
  refine ⟨hiff, fun hC ↦ ?_⟩
  have hcomp := hiff.mp hC
  have hgen : ∀ i : Fin t, ∃ g_i : OreExtension (ringHomToIntAlgHom (θ i : F i →+* F i))
      (innerSigmaDeriv (ringHomToIntAlgHom (θ i : F i →+* F i)) (s i)),
      g_i.Monic ∧ OreExtension.RightDvd g_i (X ^ n - OreExtension.C (a i)) ∧
        C_i i = skewConstacyclicCodeOfGen (ringHomToIntAlgHom (θ i : F i →+* F i))
          (innerSigmaDeriv (ringHomToIntAlgHom (θ i : F i →+* F i)) (s i)) (a i) g_i :=
    fun i ↦
      let ⟨g_i, hgi, _⟩ :=
        existsUnique_monic_generator_skewConstacyclic
          (innerSigmaDeriv (ringHomToIntAlgHom (θ i : F i →+* F i)) (s i)) (a i) (C_i i) (hcomp i)
      ⟨g_i, hgi⟩
  choose g hg_mon hg_dvd hg_eq using hgen
  let e : C ≃ ∀ i : Fin t, C_i i :=
    { toFun := fun c i ↦ ⟨proj i c.1, c.1, c.2, rfl⟩
      invFun := fun f ↦
        ⟨fun j i ↦ (f i).1 j, (hmem _).mpr fun i ↦ by
          have : proj i (fun j k ↦ (f k).1 j) = (f i).1 := rfl
          rw [this]; exact (f i).2⟩
      left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext rfl
      right_inv := fun f ↦ funext fun i ↦ Subtype.ext rfl }
  refine ⟨g, fun i ↦ ⟨hg_mon i, hg_dvd i, hg_eq i⟩, ?_⟩
  rw [Nat.card_congr e, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdim : Module.finrank (F i) (C_i i) = n - (g i).natDegree := by
    rw [hg_eq i]
    exact finrank_skewConstacyclicCodeOfGen (hg_mon i) (hg_dvd i)
  rw [Module.natCard_eq_pow_finrank (K := F i) (V := C_i i), hdim]

end MixedProductRemark

end Papers.arxiv_2501_01708
