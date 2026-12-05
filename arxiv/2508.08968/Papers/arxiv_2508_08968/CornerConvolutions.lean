module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Niepel, "Parseval-type identities
   for Gowers uniformity norms in finite abelian groups", arXiv:2508.08968,
   https://arxiv.org/abs/2508.08968. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08968.OrthogonalityIsometry

/-!
# Degenerate Cubic Averages and Corner Convolutions

Formalization of Section 5 (`main.tex` lines 834–838 and 864–890) of Martin Niepel's
*Parseval-type identities for Gowers uniformity norms in finite abelian groups*
(`arXiv:2508.08968v1`) under standard Lean axioms.

## Main declarations and source correspondence
* Remark 5.4 (`main.tex` lines 834–838): `degenerateCubicInner`, `degenerateCubicInner_not_posDef`.
* Corner convolutions (`main.tex` lines 864–885, 889): `PuncturedCube`, `punctureCube`,
  `punctureCubeAddHom`, `consCornerCube`, `fourierPuncturedCube`, `fourierCube_consCornerCube`,
  `puncturedWeightOdd`, `puncturedMultDeriv`, `multDeriv_consCornerCube`,
  `originParallelepipedEquiv`, `cornerConv`, `cornerConv_one_eq_expect_parallelepiped`,
  `cubeInnerProd_consCornerCube`, `cubeInnerProd_consCornerCube_eq_fin_one_zero`, `dualCornerConv`,
  `dualCubeInnerProd_consCornerCube`, `dualCubeInnerProd_consCornerCube_eq_fin_one_zero`,
  `cornerConv_parseval_chain`, `fourierCoeff_conj_cornerConv`, `fourierCoeff_cornerConv_neg`,
  `fourierCoeff_cornerConv`, `fourierCoeff_cornerConv_fin_one`, `cornerDefect_zero_zero`.
* Affine Poisson derivation (`main.tex` line 887): `puncturedHigherDegreeCube`,
  `puncturedCornerDefect`, `punctureHigherDegreeCubeEquiv`,
  `signedDualSubgroup_puncturedCornerDefect`, `cornerConv_eq_sum_dualCornerConv_mul_neg_char`,
  `fourierCoeff_cornerConv_via_affine_poisson`, `cornerConv_fin_three_zmod3_nonvacuous`.

## Formalization Notes
* `main.tex` line 884 (`\eqref{Corner}`, `arXiv:2508.08968v1`): canceling conjugation bars in
  $\widehat{\overline{\dot{K}(F')}} = \overline{\dot{K}(\widehat{F}')}$ flips the character sign
  via $\widehat{\overline{g}}(\chi_0) = \overline{\widehat{g}(-\chi_0)}$, giving
  $\widehat{\dot{K}(F')}(-\chi_0) = \dot{K}(\widehat{F}')(\chi_0)$ rather than $+\chi_0$
  (`corner_eq_884_sign_counterexample`, `fourierCoeff_cornerConv_neg`, `fourierCoeff_cornerConv`).
* `main.tex` line 887 (`arXiv:2508.08968v1`): the signed dual of
  $\dot{\mathcal{D}}_0\mathcal{P}^{d,1}(G)$ inside $G^{\{0,1\}^A \setminus \{0\dots 0\}}$ is
  $\dot{\mathcal{P}}^{d,d-2}(\widehat{G})$ rather than
  $\dot{\mathcal{D}}_0\mathcal{P}^{d,d-2}(\widehat{G})$
  (`signedDualSubgroup_puncturedCornerDefect`, `line_887_punctured_dual_counterexample`).
-/

public section
open Finset
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2508_08968

/-- Eight-function degenerate cubic product average over $x, a \in G$. -/
noncomputable def degenerateCubicInner {G : Type*} [AddCommGroup G] [Fintype G]
    (f : Fin 8 → G → ℂ) : ℂ :=
  𝔼 x : G, 𝔼 a : G, f 0 x * starRingEnd ℂ (f 1 (x + a)) * starRingEnd ℂ (f 2 (x + a)) *
    starRingEnd ℂ (f 3 (x + a)) * f 4 (x + 2 • a) * f 5 (x + 2 • a) *
    f 6 (x + 2 • a) * starRingEnd ℂ (f 7 (x + 3 • a))
/-- Definitional unfolding of `degenerateCubicInner`. -/
theorem degenerateCubicInner_def {G : Type*} [AddCommGroup G] [Fintype G] (f : Fin 8 → G → ℂ) :
    degenerateCubicInner f = 𝔼 x : G, 𝔼 a : G, f 0 x * starRingEnd ℂ (f 1 (x + a)) *
      starRingEnd ℂ (f 2 (x + a)) * starRingEnd ℂ (f 3 (x + a)) * f 4 (x + 2 • a) *
      f 5 (x + 2 • a) * f 6 (x + 2 • a) * starRingEnd ℂ (f 7 (x + 3 • a)) := by rfl
/-- Evaluation formula for `degenerateCubicInner`. -/
@[simp, grind =] theorem degenerateCubicInner_apply {G : Type*} [AddCommGroup G] [Fintype G]
    (f : Fin 8 → G → ℂ) : degenerateCubicInner f = 𝔼 x : G, 𝔼 a : G,
      f 0 x * starRingEnd ℂ (f 1 (x + a)) * starRingEnd ℂ (f 2 (x + a)) *
        starRingEnd ℂ (f 3 (x + a)) * f 4 (x + 2 • a) * f 5 (x + 2 • a) *
        f 6 (x + 2 • a) * starRingEnd ℂ (f 7 (x + 3 • a)) := by rfl
/-- Diagonal `degenerateCubicInner` is not positive-definite on $\mathbb{Z}/2\mathbb{Z}$. -/
theorem degenerateCubicInner_not_posDef :
    ∃ f : ZMod 2 → ℂ, f ≠ 0 ∧ degenerateCubicInner (fun _ ↦ f) = 0 := by
  let f : ZMod 2 → ℂ := fun x ↦ if x = 0 then 1 + Complex.I else (Real.sqrt 2 : ℂ)
  refine ⟨f, fun hf ↦ by simpa [f] using congrArg Complex.re (congrFun hf 0), ?_⟩
  have hf4 (y : ZMod 2) : f y ^ 4 = if y = 0 then -4 else 4 := by
    by_cases hy : y = 0
    · simp only [f, hy, ↓reduceIte]
      linear_combination (Complex.I ^ 2 + 4 * Complex.I + 5) * Complex.I_sq
    · have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      simp only [f, hy, ↓reduceIte,
        show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring, hs2]; norm_num
  have hfc4 (y : ZMod 2) : (starRingEnd ℂ (f y)) ^ 4 = f y ^ 4 := by
    rw [← map_pow, hf4 y]; by_cases hy : y = 0 <;> simp [hy, map_ofNat]
  rw [degenerateCubicInner_apply]; refine Finset.expect_eq_zero fun x _ ↦ ?_
  have hterm (a : ZMod 2) : f x * starRingEnd ℂ (f (x + a)) * starRingEnd ℂ (f (x + a)) *
      starRingEnd ℂ (f (x + a)) * f (x + 2 • a) * f (x + 2 • a) * f (x + 2 • a) *
      starRingEnd ℂ (f (x + 3 • a)) = f x ^ 4 * f (x + a) ^ 4 := by
    rw [nsmul_eq_mul, nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl,
      show ((3 : ℕ) : ZMod 2) = 1 from rfl, zero_mul, add_zero, one_mul, ← hfc4 (x + a)]; ring
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp_rw [hterm, Fintype.expect_eq_sum_div_card]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair h10.symm,
    ← mul_add, add_zero, hf4, hf4]
  by_cases hx : x = 0 <;> [rw [hx]; rw [(by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) x hx]] <;>
    simp [h10, show (1 : ZMod 2) + 1 = 0 by decide]

/-- The punctured binary cube $\{0,1\}^A \setminus \{0\dots 0\}$ with the origin vertex removed. -/
abbrev PuncturedCube (A : Type*) := {ω : A → Bool // ω ≠ fun _ ↦ false}
/-- Restriction of a map on $\{0,1\}^A$ to `PuncturedCube A`. -/
def punctureCube {A α : Type*} (p : (A → Bool) → α) : PuncturedCube A → α := fun ω ↦ p ω.1
/-- Definitional unfolding of `punctureCube`. -/
theorem punctureCube_def {A α : Type*} (p : (A → Bool) → α) :
    punctureCube p = fun ω ↦ p ω.1 := by rfl
/-- Pointwise evaluation of `punctureCube`. -/
@[simp, grind =] theorem punctureCube_apply {A α : Type*} (p : (A → Bool) → α)
    (ω : PuncturedCube A) : punctureCube p ω = p ω.1 := by rfl
/-- Additive group homomorphism restricting $K$-valued cubes to `PuncturedCube A`. -/
def punctureCubeAddHom {A K : Type*} [AddCommGroup K] : ((A → Bool) → K) →+ (PuncturedCube A → K) :=
  { toFun := punctureCube, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
/-- Function coercion of `punctureCubeAddHom` agrees with `punctureCube`. -/
theorem punctureCubeAddHom_def {A K : Type*} [AddCommGroup K] :
    (punctureCubeAddHom : ((A → Bool) → K) → (PuncturedCube A → K)) = punctureCube := by rfl
/-- Evaluation of `punctureCubeAddHom` agrees with `punctureCube`. -/
@[simp, grind =] theorem punctureCubeAddHom_apply {A K : Type*} [AddCommGroup K]
    (p : (A → Bool) → K) : punctureCubeAddHom p = punctureCube p := by rfl
/-- Assembling a cube on $\{0,1\}^A$ from `x₀` at `fun _ ↦ false` and `q` on `PuncturedCube A`. -/
def consCornerCube {A α : Type*} [Fintype A] (x₀ : α) (q : PuncturedCube A → α) : (A → Bool) → α :=
  fun ω ↦ if h : ω = (fun _ ↦ false) then x₀ else q ⟨ω, h⟩
/-- Definitional unfolding of `consCornerCube`. -/
theorem consCornerCube_def {A α : Type*} [Fintype A] (x₀ : α) (q : PuncturedCube A → α) :
    consCornerCube x₀ q = fun ω ↦ if h : ω = (fun _ ↦ false) then x₀ else q ⟨ω, h⟩ := by rfl
/-- Pointwise evaluation formula for `consCornerCube`. -/
@[grind =] theorem consCornerCube_apply {A α : Type*} [Fintype A] (x₀ : α)
    (q : PuncturedCube A → α) (ω : A → Bool) :
    consCornerCube x₀ q ω = if h : ω = (fun _ ↦ false) then x₀ else q ⟨ω, h⟩ := by rfl
/-- Evaluating `consCornerCube` at the all-`false` origin vertex yields `x₀`. -/
@[simp, grind =] theorem consCornerCube_false {A α : Type*} [Fintype A] (x₀ : α)
    (q : PuncturedCube A → α) : consCornerCube x₀ q (fun _ ↦ false) = x₀ := by
  simp [consCornerCube_apply]
/-- Evaluating `consCornerCube` at any punctured vertex `ω` yields `q ω`. -/
@[simp, grind =] theorem consCornerCube_coe {A α : Type*} [Fintype A] (x₀ : α)
    (q : PuncturedCube A → α) (ω : PuncturedCube A) : consCornerCube x₀ q ω.1 = q ω := by
  rw [consCornerCube_apply]; split_ifs with h <;> [exact absurd h ω.2; rfl]
/-- Puncturing `consCornerCube x₀ q` recovers `q`. -/
@[simp, grind =] theorem punctureCube_consCornerCube {A α : Type*} [Fintype A] (x₀ : α)
    (q : PuncturedCube A → α) : punctureCube (consCornerCube x₀ q) = q := by ext ω; simp
/-- Reassembling a cube from its origin value and `punctureCube` recovers the original cube. -/
@[simp, grind =] theorem consCornerCube_punctureCube {A α : Type*} [Fintype A]
    (p : (A → Bool) → α) : consCornerCube (p (fun _ ↦ false)) (punctureCube p) = p := by
  ext ω; rw [consCornerCube_apply]; split_ifs with h <;> [rw [h]; rfl]
/-- Vertexwise Fourier transform of a punctured function cube. -/
noncomputable def fourierPuncturedCube {A G : Type*} [AddCommGroup G] [Fintype G]
    (F' : PuncturedCube A → G → ℂ) : PuncturedCube A → AddChar G ℂ → ℂ :=
  fun ω ↦ fourierCoeff (F' ω)
/-- Definitional unfolding of `fourierPuncturedCube`. -/
theorem fourierPuncturedCube_def {A G : Type*} [AddCommGroup G] [Fintype G]
    (F' : PuncturedCube A → G → ℂ) : fourierPuncturedCube F' = fun ω ↦ fourierCoeff (F' ω) := by rfl
/-- Pointwise evaluation of `fourierPuncturedCube`. -/
@[simp, grind =] theorem fourierPuncturedCube_apply {A G : Type*} [AddCommGroup G] [Fintype G]
    (F' : PuncturedCube A → G → ℂ) (ω : PuncturedCube A) :
    fourierPuncturedCube F' ω = fourierCoeff (F' ω) := by rfl
/-- Taking `fourierCube` commutes with `consCornerCube`. -/
@[simp] theorem fourierCube_consCornerCube {A G : Type*} [Fintype A] [AddCommGroup G] [Fintype G]
    (f₀ : G → ℂ) (F' : PuncturedCube A → G → ℂ) : fourierCube (consCornerCube f₀ F') =
      consCornerCube (fourierCoeff f₀) (fourierPuncturedCube F') := by
  ext ω χ; rw [fourierCube_apply, consCornerCube_apply, consCornerCube_apply]; split_ifs <;> rfl
/-- Parity signature $|\omega| \bmod 2$ restricted to `PuncturedCube A`. -/
def puncturedWeightOdd {A : Type*} [Fintype A] (ω : PuncturedCube A) : Bool := weightOdd ω.1
/-- Definitional unfolding of `puncturedWeightOdd`. -/
theorem puncturedWeightOdd_def {A : Type*} [Fintype A] (ω : PuncturedCube A) :
    puncturedWeightOdd ω = weightOdd ω.1 := by rfl
/-- Evaluation of `puncturedWeightOdd`. -/
@[simp, grind =] theorem puncturedWeightOdd_apply {A : Type*} [Fintype A] (ω : PuncturedCube A) :
    puncturedWeightOdd ω = weightOdd ω.1 := by rfl
private lemma eq_const_false_of_cubeWeight_le_zero {A : Type*} [Fintype A] {ω : A → Bool}
    (hω : (cubeWeight ω : ℤ) ≤ 0) : ω = fun _ ↦ false := by
  have h0 : cubeWeight ω = 0 := by omega
  rw [cubeWeight_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ by cases ω a <;> decide)] at h0
  ext a; have ha := h0 a (Finset.mem_univ a)
  cases hωa : ω a <;> [rfl; (rw [hωa] at ha; simp at ha)]

/-- Additive isomorphism $G^A \simeq_+ \mathcal{D}_0\mathcal{P}^{A,1}(G)$ via
$\omega \mapsto \sum_{a \in A} \omega_a h_a$. -/
def originParallelepipedEquiv (A G : Type*) [Fintype A] [DecidableEq A] [AddCommGroup G] :
    (A → G) ≃+ cornerDefect A 0 1 G where
  toFun h := ⟨fun ω ↦ ∑ a : A, if ω a then h a else 0,
    ⟨(mem_higherDegreeCube_one_iff_sum _).mpr ⟨0, h, fun _ ↦ by simp⟩,
      fun ω hω ↦ by rw [eq_const_false_of_cubeWeight_le_zero hω]; simp⟩⟩
  invFun r i := r.1 (fun a ↦ decide (a = i))
  left_inv h := funext fun i ↦ by simp
  right_inv r := by
    obtain ⟨x, h, hr⟩ := (mem_higherDegreeCube_one_iff_sum r.1).mp r.2.1
    have hx0 : x = 0 := by simpa [hr (fun _ ↦ false)] using r.2.2 (fun _ ↦ false) (by simp)
    ext ω; dsimp only; rw [hr ω, hx0, zero_add]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hr (fun b ↦ decide (b = a)), hx0]; simp
  map_add' _ _ := Subtype.ext (funext fun ω ↦ by
    simp only [AddSubgroup.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by cases ω a <;> simp)
/-- Punctured higher-degree cube subgroup $\dot{\mathcal{P}}^{A,m}(K)$ via `punctureCubeAddHom`. -/
def puncturedHigherDegreeCube (A : Type*) [Fintype A] [DecidableEq A] (m : ℤ)
    (K : Type*) [AddCommGroup K] : AddSubgroup (PuncturedCube A → K) :=
  (higherDegreeCube A m K).map punctureCubeAddHom
/-- Definitional formula for `puncturedHigherDegreeCube`. -/
theorem puncturedHigherDegreeCube_def (A : Type*) [Fintype A] [DecidableEq A] (m : ℤ)
    (K : Type*) [AddCommGroup K] :
    puncturedHigherDegreeCube A m K = (higherDegreeCube A m K).map punctureCubeAddHom := by rfl
/-- Membership characterization for `puncturedHigherDegreeCube`. -/
@[simp, grind =] theorem mem_puncturedHigherDegreeCube_iff {A K : Type*} [Fintype A]
    [DecidableEq A] [AddCommGroup K] (m : ℤ) (q : PuncturedCube A → K) :
    q ∈ puncturedHigherDegreeCube A m K ↔
      ∃ p ∈ higherDegreeCube A m K, punctureCube p = q := by simp [puncturedHigherDegreeCube_def]
/-- Punctured corner-defect subgroup $\dot{\mathcal{D}}_{l'}\mathcal{P}^{A,l}(K)$ via
`punctureCubeAddHom`. -/
def puncturedCornerDefect (A : Type*) [Fintype A] [DecidableEq A] (l' l : ℤ)
    (K : Type*) [AddCommGroup K] : AddSubgroup (PuncturedCube A → K) :=
  (cornerDefect A l' l K).map punctureCubeAddHom
/-- Definitional formula for `puncturedCornerDefect`. -/
theorem puncturedCornerDefect_def (A : Type*) [Fintype A] [DecidableEq A] (l' l : ℤ)
    (K : Type*) [AddCommGroup K] :
    puncturedCornerDefect A l' l K = (cornerDefect A l' l K).map punctureCubeAddHom := by rfl
/-- Membership characterization for `puncturedCornerDefect`. -/
@[simp, grind =] theorem mem_puncturedCornerDefect_iff {A K : Type*} [Fintype A]
    [DecidableEq A] [AddCommGroup K] (l' l : ℤ) (q : PuncturedCube A → K) :
    q ∈ puncturedCornerDefect A l' l K ↔
      ∃ r ∈ cornerDefect A l' l K, punctureCube r = q := by simp [puncturedCornerDefect_def]
/-- Isomorphism $\mathcal{P}^{A,m}(K) \simeq_+ \dot{\mathcal{P}}^{A,m}(K)$ for $m < |A|$. -/
noncomputable def punctureHigherDegreeCubeEquiv (A : Type*) [Fintype A] [DecidableEq A]
    {m : ℤ} (hm : m < Fintype.card A) (K : Type*) [AddCommGroup K] :
    higherDegreeCube A m K ≃+ puncturedHigherDegreeCube A m K := by
  let φ : higherDegreeCube A m K →+ puncturedHigherDegreeCube A m K :=
    { toFun := fun Q ↦ ⟨punctureCube Q.1, (mem_puncturedHigherDegreeCube_iff m _).mpr
        ⟨Q.1, Q.2, rfl⟩⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine AddEquiv.ofBijective φ ⟨?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]; intro Q hQ
    have hpunc (ω : A → Bool) (hω : ω ≠ fun _ ↦ false) : Q.1 ω = 0 :=
      congrFun (congrArg Subtype.val hQ) ⟨ω, hω⟩
    let ω_emp : {a : A // a ∉ (Finset.univ : Finset A)} → Bool :=
      fun a ↦ False.elim (a.2 (Finset.mem_univ a.1))
    have hbd := congrFun
      (((mem_higherDegreeCube_iff_forall_lt Q.1).mp Q.2) Finset.univ (by simpa using hm)) ω_emp
    rw [boundarySub_apply, Pi.zero_apply,
      Fintype.sum_eq_single (fun _ : (Finset.univ : Finset A) ↦ false)] at hbd
    · rw [show faceSubIncl Finset.univ (fun _ ↦ false) ω_emp = fun _ ↦ false by ext a; simp,
        show cubeWeight (fun _ : (Finset.univ : Finset A) ↦ false) = 0 by
          rw [cubeWeight_eq_sum]; simp, pow_zero, one_zsmul] at hbd
      ext ω; by_cases hω : ω = fun _ ↦ false <;> [exact hω ▸ hbd; exact hpunc ω hω]
    · intro ωU hne
      rw [hpunc _ (fun heq ↦ hne (funext fun ⟨a, ha⟩ ↦ by simpa [ha] using congrFun heq a)),
        smul_zero]
  · obtain ⟨Q, hQ, hQq⟩ := (mem_puncturedHigherDegreeCube_iff m q).mp hq
    exact ⟨⟨Q, hQ⟩, Subtype.ext hQq⟩

section MainTheory
variable {A G K : Type*} [Fintype A] [DecidableEq A]

/-- Forward evaluation of `originParallelepipedEquiv`. -/
@[simp, grind =] theorem originParallelepipedEquiv_apply [AddCommGroup G] (h : A → G)
    (ω : A → Bool) : (originParallelepipedEquiv A G h : (A → Bool) → G) ω =
      ∑ a : A, if ω a then h a else 0 := by rfl
/-- Inverse evaluation of `originParallelepipedEquiv`. -/
@[simp, grind =] theorem originParallelepipedEquiv_symm_apply [AddCommGroup G]
    (r : cornerDefect A 0 1 G) (i : A) :
    (originParallelepipedEquiv A G).symm r i = r.1 (fun a ↦ decide (a = i)) := by rfl
/-- Evaluation of `punctureHigherDegreeCubeEquiv`. -/
@[simp, grind =] theorem punctureHigherDegreeCubeEquiv_apply [AddCommGroup K] {m : ℤ}
    (hm : m < Fintype.card A) (Q : higherDegreeCube A m K) :
    (punctureHigherDegreeCubeEquiv A hm K Q : PuncturedCube A → K) = punctureCube Q.1 := by rfl
/-- Punctured product $\prod_{\omega \neq 0} \mathcal{C}^{|\omega|} F'_\omega(q(\omega))$. -/
def puncturedMultDeriv (q : PuncturedCube A → K) (F' : PuncturedCube A → K → ℂ) : ℂ :=
  ∏ ω : PuncturedCube A, signConj (weightOdd ω.1) (F' ω (q ω))
/-- Definitional unfolding of `puncturedMultDeriv`. -/
theorem puncturedMultDeriv_def (q : PuncturedCube A → K) (F' : PuncturedCube A → K → ℂ) :
    puncturedMultDeriv q F' = ∏ ω : PuncturedCube A, signConj (weightOdd ω.1) (F' ω (q ω)) := by rfl
/-- Evaluation formula for `puncturedMultDeriv`. -/
@[simp, grind =] theorem puncturedMultDeriv_apply (q : PuncturedCube A → K)
    (F' : PuncturedCube A → K → ℂ) :
    puncturedMultDeriv q F' = ∏ ω : PuncturedCube A, signConj (weightOdd ω.1) (F' ω (q ω)) := by rfl
private lemma signed_prod_puncture_split (g : (A → Bool) → ℂ) :
    (∏ ω : A → Bool, signConj (weightOdd ω) (g ω)) =
      g (fun _ ↦ false) * ∏ ω : PuncturedCube A, signConj (weightOdd ω.1) (g ω.1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (fun _ : A ↦ false)),
    weightOdd_const_false, signConj_false]
  exact congrArg _ (Finset.prod_bij (fun ω hω ↦ ⟨ω, (Finset.mem_erase.mp hω).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ω _ ↦ ⟨ω.1, Finset.mem_erase.mpr ⟨ω.2, Finset.mem_univ _⟩, rfl⟩) fun _ _ ↦ rfl)
/-- Origin-vertex splitting for `multDeriv` on `consCornerCube f₀ F'`. -/
theorem multDeriv_consCornerCube (p : (A → Bool) → K) (f₀ : K → ℂ) (F' : PuncturedCube A → K → ℂ) :
    multDeriv p (consCornerCube f₀ F') =
      f₀ (p (fun _ ↦ false)) * puncturedMultDeriv (punctureCube p) F' := by
  rw [multDeriv_apply, signed_prod_puncture_split, consCornerCube_false, puncturedMultDeriv_apply]
  exact congrArg _ (Finset.prod_congr rfl fun ω _ ↦ by rw [consCornerCube_coe, punctureCube_apply])
private noncomputable def cornerZeroSplitEquiv [AddCommGroup K] {l : ℤ} (hl : 0 ≤ l) :
    K × cornerDefect A 0 l K ≃ higherDegreeCube A l K :=
  (Equiv.prodCongr (degZeroEquiv A K).toEquiv (Equiv.refl _)).trans
    (higherDegreeCubeCornerSplitEquiv (A := A) (G := K) hl).symm.toEquiv
private lemma cornerZeroSplitEquiv_apply [AddCommGroup K] {l : ℤ} (hl : 0 ≤ l)
    (q : K × cornerDefect A 0 l K) (ω : A → Bool) :
    ((cornerZeroSplitEquiv (A := A) hl q) : (A → Bool) → K) ω = q.1 + q.2.1 ω := by
  change ((higherDegreeCubeCornerSplitEquiv hl).symm
    (degZeroEquiv A K q.1, q.2) : (A → Bool) → K) ω = _
  rw [higherDegreeCubeCornerSplitEquiv_symm_apply, degZeroEquiv_apply]
private lemma multDeriv_cornerZeroSplitEquiv [AddCommGroup K] {l : ℤ} (hl : 0 ≤ l)
    (f₀ : K → ℂ) (F' : PuncturedCube A → K → ℂ) (q : K × cornerDefect A 0 l K) :
    multDeriv ((cornerZeroSplitEquiv (A := A) hl q) : (A → Bool) → K) (consCornerCube f₀ F') =
      f₀ q.1 * puncturedMultDeriv (fun ω ↦ q.1 + q.2.1 ω.1) F' := by
  rw [multDeriv_consCornerCube, cornerZeroSplitEquiv_apply, q.2.2.2 _ (by simp), add_zero]
  congr 2; ext ω; rw [punctureCube_apply, cornerZeroSplitEquiv_apply]
private noncomputable def punctureCornerDefectZeroEquiv [AddCommGroup K] (l : ℤ) :
    cornerDefect A 0 l K ≃+ puncturedCornerDefect A 0 l K := by
  let φ : cornerDefect A 0 l K →+ puncturedCornerDefect A 0 l K :=
    { toFun := fun r ↦ ⟨punctureCube r.1, (mem_puncturedCornerDefect_iff 0 l _).mpr
        ⟨r.1, r.2, rfl⟩⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine AddEquiv.ofBijective φ ⟨fun r₁ r₂ h ↦ Subtype.ext (funext fun ω ↦ ?_), fun ⟨q, hq⟩ ↦ ?_⟩
  · by_cases hω : ω = fun _ ↦ false
    · subst hω; rw [r₁.2.2 _ (by simp), r₂.2.2 _ (by simp)]
    · exact congrFun (congrArg Subtype.val h) ⟨ω, hω⟩
  · obtain ⟨r, hr, hrq⟩ := (mem_puncturedCornerDefect_iff 0 l q).mp hq
    exact ⟨⟨r, hr⟩, Subtype.ext hrq⟩
/-- The degree-$(0,0)$ corner-defect subgroup $\mathcal{D}_0\mathcal{P}^{A,0}(K)$ is trivial. -/
@[simp] theorem cornerDefect_zero_zero [AddCommGroup K] : cornerDefect A 0 0 K = ⊥ := by
  ext R; rw [mem_cornerDefect_iff, AddSubgroup.mem_bot, mem_higherDegreeCube_zero_iff]
  refine ⟨fun ⟨⟨c, hc⟩, h0⟩ ↦ ?_, fun hR ↦ by subst hR; exact ⟨⟨0, rfl⟩, fun _ _ ↦ rfl⟩⟩
  have hc0 : c = 0 := by simpa [hc] using h0 (fun _ ↦ false) (by simp)
  subst hc0; exact hc

variable [AddCommGroup G]
/-- Primal $U^{A,l}$-corner convolution $\dot{K}_{A,l}(F') : G \to \mathbb{C}$. -/
noncomputable def cornerConv [Finite G] (l : ℤ) (F' : PuncturedCube A → G → ℂ) (x : G) : ℂ :=
  subgroupExpect (cornerDefect A 0 l G) (fun r ↦ puncturedMultDeriv (fun ω ↦ x + r ω.1) F')
/-- Function-level definitional formula for `cornerConv`. -/
theorem cornerConv_def [Finite G] (l : ℤ) (F' : PuncturedCube A → G → ℂ) : cornerConv l F' =
    fun x ↦ subgroupExpect (cornerDefect A 0 l G)
      (fun r ↦ puncturedMultDeriv (fun ω ↦ x + r ω.1) F') := by rfl
/-- Pointwise evaluation formula for `cornerConv`. -/
@[simp, grind =] theorem cornerConv_apply [Finite G] (l : ℤ) (F' : PuncturedCube A → G → ℂ)
    (x : G) : cornerConv l F' x = subgroupExpect (cornerDefect A 0 l G)
      (fun r ↦ puncturedMultDeriv (fun ω ↦ x + r ω.1) F') := by rfl
/-- Degree-$1$ specialization of `cornerConv` as an expectation over side parameters $h \in G^A$. -/
theorem cornerConv_one_eq_expect_parallelepiped [Fintype G] (F' : PuncturedCube A → G → ℂ)
    (x : G) : cornerConv (A := A) 1 F' x = 𝔼 h : A → G, ∏ ω : PuncturedCube A,
      signConj (weightOdd ω.1) (F' ω (x + ∑ a : A, if ω.1 a then h a else 0)) := by
  classical
  let _ := Fintype.ofFinite (cornerDefect A 0 1 G)
  rw [cornerConv_apply, subgroupExpect_eq_fintype_expect]
  exact (Fintype.expect_equiv (originParallelepipedEquiv A G).toEquiv _ _ fun _ ↦ rfl).symm
/-- Primal factorization $\langle \mathrm{consCornerCube}(f_0, F') \rangle_{A,l} =
\mathbb{E}_x f_0(x)\,\dot{K}_{A,l}(F')(x)$ for $l \ge 0$. -/
theorem cubeInnerProd_consCornerCube [Fintype G] {l : ℤ} (hl : 0 ≤ l)
    (f₀ : G → ℂ) (F' : PuncturedCube A → G → ℂ) :
    cubeInnerProd (A := A) l (consCornerCube f₀ F') = 𝔼 x : G, f₀ x * cornerConv l F' x := by
  classical
  let _ := Fintype.ofFinite (higherDegreeCube A l G)
  let _ := Fintype.ofFinite (cornerDefect A 0 l G)
  rw [cubeInnerProd_apply, subgroupExpect_eq_fintype_expect,
    ← Fintype.expect_equiv (cornerZeroSplitEquiv (A := A) hl)
      (fun q ↦ f₀ q.1 * puncturedMultDeriv (fun ω ↦ q.1 + q.2.1 ω.1) F') _
      fun q ↦ (multDeriv_cornerZeroSplitEquiv hl f₀ F' q).symm,
    ← Finset.univ_product_univ, Finset.expect_product]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  dsimp only; rw [← Finset.mul_expect, cornerConv_apply, subgroupExpect_eq_fintype_expect]
/-- Binary $(1,0)$ form $\langle \mathrm{consCornerCube}(f_0, F') \rangle_{A,l} =
\langle f_0, \overline{\dot{K}_{A,l}(F')} \rangle_{1,0}$ for $l \ge 0$. -/
theorem cubeInnerProd_consCornerCube_eq_fin_one_zero [Finite G] {l : ℤ} (hl : 0 ≤ l)
    (f₀ : G → ℂ) (F' : PuncturedCube A → G → ℂ) :
    cubeInnerProd (A := A) l (consCornerCube f₀ F') = cubeInnerProd (A := Fin 1) 0
      (fun b ↦ if b 0 then (fun x ↦ starRingEnd ℂ (cornerConv l F' x)) else f₀) := by
  let _ := Fintype.ofFinite G; rw [cubeInnerProd_consCornerCube hl, cubeInnerProd_fin_one_zero]
  exact Finset.expect_congr rfl fun x _ ↦ by simp
/-- Dual $U^{A,m}$-corner convolution $\dot{K}_{A,m}(\widehat{F}') : \widehat{G} \to \mathbb{C}$. -/
noncomputable def dualCornerConv [Finite G] (m : ℤ)
    (Fhat' : PuncturedCube A → AddChar G ℂ → ℂ) (χ₀ : AddChar G ℂ) : ℂ :=
  subgroupSum (cornerDefect A 0 m (AddChar G ℂ))
    (fun R ↦ puncturedMultDeriv (fun ω ↦ χ₀ + R ω.1) Fhat')
/-- Function-level definitional formula for `dualCornerConv`. -/
theorem dualCornerConv_def [Finite G] (m : ℤ) (Fhat' : PuncturedCube A → AddChar G ℂ → ℂ) :
    dualCornerConv m Fhat' = fun χ₀ ↦ subgroupSum (cornerDefect A 0 m (AddChar G ℂ))
      (fun R ↦ puncturedMultDeriv (fun ω ↦ χ₀ + R ω.1) Fhat') := by rfl
/-- Pointwise evaluation formula for `dualCornerConv`. -/
@[simp, grind =] theorem dualCornerConv_apply [Finite G] (m : ℤ)
    (Fhat' : PuncturedCube A → AddChar G ℂ → ℂ) (χ₀ : AddChar G ℂ) :
    dualCornerConv m Fhat' χ₀ = subgroupSum (cornerDefect A 0 m (AddChar G ℂ))
      (fun R ↦ puncturedMultDeriv (fun ω ↦ χ₀ + R ω.1) Fhat') := by rfl
/-- Dual factorization $\langle \mathrm{consCornerCube}(\widehat{f}_0, \widehat{F}') \rangle_{A,m} =
\sum_{\chi_0} \widehat{f}_0(\chi_0)\,\dot{K}_{A,m}(\widehat{F}')(\chi_0)$ for $m \ge 0$. -/
theorem dualCubeInnerProd_consCornerCube [Finite G] {m : ℤ} (hm : 0 ≤ m)
    (fhat₀ : AddChar G ℂ → ℂ) (Fhat' : PuncturedCube A → AddChar G ℂ → ℂ) :
    dualCubeInnerProd (A := A) m (consCornerCube fhat₀ Fhat') =
      ∑ χ₀ : AddChar G ℂ, fhat₀ χ₀ * dualCornerConv m Fhat' χ₀ := by
  classical
  let _ := Fintype.ofFinite (higherDegreeCube A m (AddChar G ℂ))
  let _ := Fintype.ofFinite (cornerDefect A 0 m (AddChar G ℂ))
  rw [dualCubeInnerProd_apply, subgroupSum_eq_fintype_sum,
    ← Fintype.sum_equiv (cornerZeroSplitEquiv (A := A) hm)
      (fun Q ↦ fhat₀ Q.1 * puncturedMultDeriv (fun ω ↦ Q.1 + Q.2.1 ω.1) Fhat') _
      fun Q ↦ (multDeriv_cornerZeroSplitEquiv hm fhat₀ Fhat' Q).symm,
    ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun χ₀ _ ↦ ?_
  dsimp only; rw [← Finset.mul_sum, dualCornerConv_apply, subgroupSum_eq_fintype_sum]
/-- Dual $(1,0)$ form $\langle \mathrm{consCornerCube}(\widehat{f}_0, \widehat{F}') \rangle_{A,m} =
\langle \widehat{f}_0, \overline{\dot{K}_{A,m}(\widehat{F}')} \rangle_{1,0}$ for $m \ge 0$. -/
theorem dualCubeInnerProd_consCornerCube_eq_fin_one_zero [Finite G] {m : ℤ} (hm : 0 ≤ m)
    (fhat₀ : AddChar G ℂ → ℂ) (Fhat' : PuncturedCube A → AddChar G ℂ → ℂ) :
    dualCubeInnerProd (A := A) m (consCornerCube fhat₀ Fhat') = dualCubeInnerProd (A := Fin 1) 0
      (fun b ↦ if b 0 then (fun χ ↦ starRingEnd ℂ (dualCornerConv m Fhat' χ)) else fhat₀) := by
  rw [dualCubeInnerProd_consCornerCube hm, dualCubeInnerProd_fin_one_zero]
  exact Finset.sum_congr rfl fun χ₀ _ ↦ by simp
omit [Fintype A] [DecidableEq A] in
private lemma fourierCoeff_char_eq_ite [Fintype G] [DecidableEq (AddChar G ℂ)] (ψ : AddChar G ℂ) :
    fourierCoeff (fun x : G ↦ ψ x) = fun χ ↦ if χ = ψ then 1 else 0 := by
  have hsymm : (fourierTransformLinearEquiv G).symm (fun χ ↦ if χ = ψ then 1 else 0) =
      fun x : G ↦ ψ x := by
    ext x; rw [fourierTransformLinearEquiv_symm_apply,
      Fintype.sum_eq_single ψ fun χ hχ ↦ by simp [hχ]]; simp
  rw [← hsymm, ← fourierTransformLinearEquiv_apply]
  exact (fourierTransformLinearEquiv G).apply_symm_apply _
/-- Four-step Parseval inner-product chain for $0 \le l < |A|$ against $f_0 : G \to \mathbb{C}$. -/
theorem cornerConv_parseval_chain [Fintype G] {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A)
    (f₀ : G → ℂ) (F' : PuncturedCube A → G → ℂ) :
    let m : ℤ := (Fintype.card A : ℤ) - l - 1
    let t₁ := dualCubeInnerProd (A := Fin 1) 0 (fun b ↦
      if b 0 then fourierCoeff (fun x ↦ starRingEnd ℂ (cornerConv l F' x)) else fourierCoeff f₀)
    let t₂ := cubeInnerProd (A := Fin 1) 0
      (fun b ↦ if b 0 then (fun x ↦ starRingEnd ℂ (cornerConv l F' x)) else f₀)
    let t₃ := cubeInnerProd (A := A) l (consCornerCube f₀ F')
    let t₄ := dualCubeInnerProd (A := A) m (fourierCube (consCornerCube f₀ F'))
    let t₅ := dualCubeInnerProd (A := Fin 1) 0 (fun b ↦ if b 0
      then (fun χ ↦ starRingEnd ℂ (dualCornerConv m (fourierPuncturedCube F') χ))
      else fourierCoeff f₀)
    t₁ = t₂ ∧ t₂ = t₃ ∧ t₃ = t₄ ∧ t₄ = t₅ := by
  let g : G → ℂ := fun x ↦ starRingEnd ℂ (cornerConv l F' x)
  refine ⟨?_, (cubeInnerProd_consCornerCube_eq_fin_one_zero hl₀ f₀ F').symm,
    cubeInnerProd_eq_dualCubeInnerProd_fourierCube l (consCornerCube f₀ F'), ?_⟩
  · have hp := parseval_gowers_innerProd (G := G) 1 0 (fun b ↦ if b 0 then g else f₀)
    have hfc : fourierCube (fun b : Fin 1 → Bool ↦ if b 0 then g else f₀) =
        fun b ↦ if b 0 then fourierCoeff g else fourierCoeff f₀ := by
      ext b χ; rw [fourierCube_apply]; cases b 0 <;> rfl
    rw [show ((1 : ℕ) : ℤ) - 0 - 1 = 0 from rfl, hfc] at hp; exact hp.symm
  · rw [fourierCube_consCornerCube]
    exact dualCubeInnerProd_consCornerCube_eq_fin_one_zero (by omega) _ _
/-- Conjugate Fourier identity for `cornerConv l F'` when $0 \le l < |A|$. -/
theorem fourierCoeff_conj_cornerConv [Fintype G] {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A)
    (F' : PuncturedCube A → G → ℂ) (χ₀ : AddChar G ℂ) :
    fourierCoeff (fun x ↦ starRingEnd ℂ (cornerConv l F' x)) χ₀ = starRingEnd ℂ
      (dualCornerConv ((Fintype.card A : ℤ) - l - 1) (fourierPuncturedCube F') χ₀) := by
  classical
  obtain ⟨h12, h23, h34, h45⟩ := cornerConv_parseval_chain hl₀ hl (fun x ↦ χ₀ x) F'
  have h15 := h12.trans (h23.trans (h34.trans h45))
  rw [dualCubeInnerProd_fin_one_zero, dualCubeInnerProd_fin_one_zero] at h15
  simp only [Bool.false_eq_true, ↓reduceIte, fourierCoeff_char_eq_ite χ₀] at h15
  rw [Fintype.sum_eq_single χ₀ fun χ hχ ↦ by simp [hχ],
    Fintype.sum_eq_single χ₀ fun χ hχ ↦ by simp [hχ]] at h15
  simp only [↓reduceIte, one_mul] at h15; simpa using congrArg (starRingEnd ℂ) h15
/-- Negated-character Fourier duality for `cornerConv l F'` when $0 \le l < |A|$. -/
theorem fourierCoeff_cornerConv_neg [Fintype G] {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A)
    (F' : PuncturedCube A → G → ℂ) (χ₀ : AddChar G ℂ) : fourierCoeff (cornerConv l F') (-χ₀) =
      dualCornerConv ((Fintype.card A : ℤ) - l - 1) (fourierPuncturedCube F') χ₀ := by
  have h := fourierCoeff_conj_cornerConv hl₀ hl F' χ₀
  rw [fourierCoeff_conj] at h; simpa using congrArg (starRingEnd ℂ) h
/-- Fourier duality for `cornerConv l F'` when $0 \le l < |A|$. -/
theorem fourierCoeff_cornerConv [Fintype G] {l : ℤ} (hl₀ : 0 ≤ l) (hl : l < Fintype.card A)
    (F' : PuncturedCube A → G → ℂ) (χ₀ : AddChar G ℂ) : fourierCoeff (cornerConv l F') χ₀ =
      dualCornerConv ((Fintype.card A : ℤ) - l - 1) (fourierPuncturedCube F') (-χ₀) := by
  simpa using fourierCoeff_cornerConv_neg hl₀ hl F' (-χ₀)
/-- Degree-$1$ Fourier duality for `cornerConv` on $\mathrm{Fin}\,d$ when $d \ge 2$. -/
theorem fourierCoeff_cornerConv_fin_one [Fintype G] {d : ℕ} (hd : 2 ≤ d)
    (F' : PuncturedCube (Fin d) → G → ℂ) (χ₀ : AddChar G ℂ) :
    fourierCoeff (cornerConv (A := Fin d) 1 F') χ₀ =
      dualCornerConv (A := Fin d) ((d : ℤ) - 2) (fourierPuncturedCube F') (-χ₀) := by
  have h := fourierCoeff_cornerConv (A := Fin d) (l := 1) (by omega)
    (by rw [Fintype.card_fin]; omega) F' χ₀
  rw [Fintype.card_fin, show (d : ℤ) - 1 - 1 = (d : ℤ) - 2 by omega] at h; exact h
/-- Signed dual of `puncturedCornerDefect A 0 l G` is `puncturedHigherDegreeCube` ($l \ge 0$). -/
theorem signedDualSubgroup_puncturedCornerDefect [Finite G] {l : ℤ} (hl : 0 ≤ l) :
    signedDualSubgroup (puncturedWeightOdd (A := A)) (puncturedCornerDefect A 0 l G) =
      puncturedHigherDegreeCube A ((Fintype.card A : ℤ) - l - 1) (AddChar G ℂ) := by
  ext P'; rw [mem_signedDualSubgroup_iff, mem_puncturedHigherDegreeCube_iff]
  refine ⟨fun hP' ↦ ?_, fun ⟨P, hP, hPP'⟩ r' hr' ↦ ?_⟩
  · let χ₀ : AddChar G ℂ := -∑ ω : PuncturedCube A, signInt (weightOdd ω.1) • P' ω
    refine ⟨consCornerCube χ₀ P', ?_, punctureCube_consCornerCube χ₀ P'⟩
    rw [← signedDualSubgroup_higherDegreeCube, mem_signedDualSubgroup_iff]; intro p hp
    let x : G := p (fun _ ↦ false); let r : (A → Bool) → G := p - fun _ ↦ x
    have hr : r ∈ cornerDefect A 0 l G :=
      ⟨sub_mem hp (higherDegreeCube_mono hl ((mem_higherDegreeCube_zero_iff _).mpr ⟨x, rfl⟩)),
        fun ω hω ↦ by rw [eq_const_false_of_cubeWeight_le_zero hω]; simp [r, x]⟩
    rw [signed_prod_puncture_split (fun ω ↦ consCornerCube χ₀ P' ω (p ω))]
    simp only [consCornerCube_false, consCornerCube_coe]
    simp_rw [show ∀ ω : PuncturedCube A, p ω.1 = x + r ω.1 by intro ω; simp [r, x, add_sub_cancel],
      AddChar.map_add_eq_mul, signConj_mul, Finset.prod_mul_distrib]
    have hr1 := hP' (punctureCube r) ((mem_puncturedCornerDefect_iff 0 l _).mpr ⟨r, hr, rfl⟩)
    simp_rw [puncturedWeightOdd_apply, punctureCube_apply] at hr1
    have hxprod : ∏ ω : PuncturedCube A, signConj (weightOdd ω.1) (P' ω x) =
        (∑ ω : PuncturedCube A, signInt (weightOdd ω.1) • P' ω) x := by
      rw [AddChar.sum_apply]; exact Finset.prod_congr rfl fun ω _ ↦ signConj_char_apply _ _ x
    rw [hr1, mul_one, hxprod, ← AddChar.add_apply, neg_add_cancel, AddChar.zero_apply]
  · subst hPP'; obtain ⟨r, hr, rfl⟩ := (mem_puncturedCornerDefect_iff 0 l r').mp hr'
    rw [← signedDualSubgroup_higherDegreeCube, mem_signedDualSubgroup_iff] at hP
    have hfull := hP r hr.1
    rw [signed_prod_puncture_split (fun ω ↦ P ω (r ω)), hr.2 _ (by simp), AddChar.map_zero_eq_one,
      one_mul] at hfull
    simpa [puncturedWeightOdd_apply] using hfull
/-- Affine Poisson character expansion of `cornerConv l F' x` for $0 \le l < |A|$. -/
theorem cornerConv_eq_sum_dualCornerConv_mul_neg_char [Fintype G] {l : ℤ} (hl₀ : 0 ≤ l)
    (hl : l < Fintype.card A) (F' : PuncturedCube A → G → ℂ) (x : G) :
    cornerConv l F' x = ∑ χ₀ : AddChar G ℂ,
      dualCornerConv ((Fintype.card A : ℤ) - l - 1) (fourierPuncturedCube F') χ₀ * (-χ₀) x := by
  classical
  let m : ℤ := (Fintype.card A : ℤ) - l - 1
  have ⟨hm₀, hm⟩ : 0 ≤ m ∧ m < Fintype.card A := ⟨by omega, by omega⟩
  let _ := Fintype.ofFinite (cornerDefect A 0 l G)
  let _ := Fintype.ofFinite (puncturedCornerDefect A 0 l G)
  let _ := Fintype.ofFinite (puncturedHigherDegreeCube A m (AddChar G ℂ))
  let _ := Fintype.ofFinite (cornerDefect A 0 m (AddChar G ℂ))
  have hcoset : cornerConv l F' x = cosetExpect (puncturedCornerDefect A 0 l G) (fun _ ↦ x)
      (fun q ↦ ∏ ω : PuncturedCube A, signConj (puncturedWeightOdd ω) (F' ω (q ω))) := by
    rw [cornerConv_apply, cosetExpect_eq_subgroupExpect, subgroupExpect_eq_fintype_expect,
      subgroupExpect_eq_fintype_expect]
    refine Fintype.expect_equiv (punctureCornerDefectZeroEquiv (A := A) (K := G) l).toEquiv _ _
      fun r ↦ ?_
    rw [puncturedMultDeriv_apply]; refine Finset.prod_congr rfl fun ω _ ↦ ?_
    have hr' : ((punctureCornerDefectZeroEquiv (A := A) (K := G) l).toEquiv r :
        PuncturedCube A → G) ω = r.1 ω.1 := rfl
    rw [puncturedWeightOdd_apply, Pi.add_apply, hr', add_comm x]
  rw [hcoset, higher_order_poisson_affine, signedDualSubgroup_puncturedCornerDefect hl₀,
    subgroupSum_eq_fintype_sum]
  let eAll := (cornerZeroSplitEquiv (A := A) (K := AddChar G ℂ) hm₀).trans
    (punctureHigherDegreeCubeEquiv A hm (AddChar G ℂ)).toEquiv
  rw [← Fintype.sum_equiv eAll
    (fun p : AddChar G ℂ × cornerDefect A 0 m (AddChar G ℂ) ↦
      puncturedMultDeriv (fun ω ↦ p.1 + p.2.1 ω.1) (fourierPuncturedCube F') * (-p.1) x) _
    fun p ↦ ?_]
  · rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun χ₀ _ ↦ ?_
    dsimp only; rw [← Finset.sum_mul, dualCornerConv_apply, subgroupSum_eq_fintype_sum]
  · set Q := cornerZeroSplitEquiv (A := A) hm₀ p
    have hQω : ∀ ω : A → Bool, Q.1 ω = p.1 + p.2.1 ω := cornerZeroSplitEquiv_apply hm₀ p
    have heAll : ∀ ω : PuncturedCube A, (eAll p).1 ω = Q.1 ω.1 := fun _ ↦ rfl
    have hmemQ : Q.1 ∈ signedDualSubgroup (weightOdd (A := A)) (higherDegreeCube A l G) := by
      rw [signedDualSubgroup_higherDegreeCube]; exact Q.2
    have hfull := (mem_signedDualSubgroup_iff _ _ Q.1).mp hmemQ (fun _ ↦ x)
      (higherDegreeCube_mono hl₀ ((mem_higherDegreeCube_zero_iff _).mpr ⟨x, rfl⟩))
    rw [signed_prod_puncture_split (fun ω ↦ Q.1 ω x), hQω, p.2.2.2 _ (by simp), add_zero] at hfull
    have hphase : ∏ ω : PuncturedCube A, ((eAll p).1 ω) (signInt (puncturedWeightOdd ω) • x) =
        (-p.1) x := by
      rw [show (∏ ω : PuncturedCube A, ((eAll p).1 ω) (signInt (puncturedWeightOdd ω) • x)) =
          ∏ ω : PuncturedCube A, signConj (weightOdd ω.1) (Q.1 ω.1 x) from
        Finset.prod_congr rfl fun ω _ ↦ by
          rw [heAll ω, puncturedWeightOdd_apply, signConj_char_apply']]
      rw [← one_mul (∏ ω : PuncturedCube A, _),
        show (1 : ℂ) = (-p.1) x * p.1 x by rw [← AddChar.add_apply, neg_add_cancel]; simp,
        mul_assoc, hfull, mul_one]
    rw [← hphase, puncturedMultDeriv_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ω _ ↦ by
      rw [fourierPuncturedCube_apply, puncturedWeightOdd_apply, heAll ω, hQω ω.1]
/-- Alternative derivation of `fourierCoeff_cornerConv_neg` via `higher_order_poisson_affine`. -/
theorem fourierCoeff_cornerConv_via_affine_poisson [Fintype G] {l : ℤ} (hl₀ : 0 ≤ l)
    (hl : l < Fintype.card A) (F' : PuncturedCube A → G → ℂ) (χ₀ : AddChar G ℂ) :
    fourierCoeff (cornerConv l F') (-χ₀) =
      dualCornerConv ((Fintype.card A : ℤ) - l - 1) (fourierPuncturedCube F') χ₀ := by
  let m : ℤ := (Fintype.card A : ℤ) - l - 1
  have hfn : cornerConv l F' = (fourierTransformLinearEquiv G).symm
      (fun χ ↦ dualCornerConv m (fourierPuncturedCube F') (-χ)) := by
    ext x; rw [cornerConv_eq_sum_dualCornerConv_mul_neg_char hl₀ hl F' x,
      fourierTransformLinearEquiv_symm_apply]
    exact Fintype.sum_equiv (Equiv.neg (AddChar G ℂ)) _ _ fun χ ↦ by simp
  have hfc := congrArg (fourierTransformLinearEquiv G) hfn
  rw [(fourierTransformLinearEquiv G).apply_symm_apply, fourierTransformLinearEquiv_apply] at hfc
  simpa using congrFun hfc (-χ₀)
end MainTheory

private lemma exists_nontrivial_char_zmod3 : ∃ ψ : AddChar (ZMod 3) ℂ, ψ ≠ 0 ∧ -ψ ≠ ψ := by
  obtain ⟨ψ, hψ⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [AddChar.card_eq, ZMod.card 3]; decide) (0 : AddChar (ZMod 3) ℂ)
  refine ⟨ψ, hψ, fun hneg ↦ hψ ?_⟩
  have h2 : ψ + ψ = 0 := eq_neg_iff_add_eq_zero.mp hneg.symm
  ext x; have hx3 : x + x + x = 0 := by fin_cases x <;> decide
  calc ψ x = (ψ + ψ + ψ) x := by rw [h2, zero_add]
    _ = 1 := by simp [← AddChar.map_add_eq_mul, hx3]
/-- Counterexample on $G = \mathbb{Z}/3\mathbb{Z}$, $A = \mathrm{Fin}\,2$, $l = 1$ showing
$\widehat{\dot{K}_{2,1}(F')}(\psi) \neq \dot{K}_{2,0}(\widehat{F}')(\psi)$ while
$\widehat{\dot{K}_{2,1}(F')}(-\psi) = \dot{K}_{2,0}(\widehat{F}')(\psi)$. -/
theorem corner_eq_884_sign_counterexample :
    ∃ (F' : PuncturedCube (Fin 2) → ZMod 3 → ℂ) (ψ : AddChar (ZMod 3) ℂ),
      fourierCoeff (cornerConv (A := Fin 2) 1 F') ψ ≠
        dualCornerConv (A := Fin 2) 0 (fourierPuncturedCube F') ψ ∧
      fourierCoeff (cornerConv (A := Fin 2) 1 F') (-ψ) =
        dualCornerConv (A := Fin 2) 0 (fourierPuncturedCube F') ψ := by
  classical
  obtain ⟨ψ, _, hneg⟩ := exists_nontrivial_char_zmod3
  let F' : PuncturedCube (Fin 2) → ZMod 3 → ℂ := fun _ x ↦ ψ x
  have hdual (χ : AddChar (ZMod 3) ℂ) :
      dualCornerConv (A := Fin 2) 0 (fourierPuncturedCube F') χ =
        ∏ ω : PuncturedCube (Fin 2), signConj (weightOdd ω.1) (if χ = ψ then 1 else 0) := by
    rw [dualCornerConv_apply, cornerDefect_zero_zero, subgroupSum_eq_fintype_sum,
      Fintype.sum_unique, puncturedMultDeriv_apply]
    have hd0 : (default : (⊥ : AddSubgroup ((Fin 2 → Bool) → AddChar (ZMod 3) ℂ))).1 = 0 :=
      congrArg Subtype.val (Subsingleton.elim default 0)
    exact Finset.prod_congr rfl fun ω _ ↦ by
      rw [fourierPuncturedCube_apply, hd0, Pi.zero_apply, add_zero, fourierCoeff_char_eq_ite ψ]
  refine ⟨F', ψ, ?_, by
    simpa using fourierCoeff_cornerConv_neg (A := Fin 2) (l := 1) (by omega)
      (by rw [Fintype.card_fin]; omega) F' ψ⟩
  rw [fourierCoeff_cornerConv_fin_one (by decide : 2 ≤ 2) F' ψ,
    show ((2 : ℕ) : ℤ) - 2 = 0 from rfl, hdual (-ψ), hdual ψ]
  let ω₀ : PuncturedCube (Fin 2) := ⟨fun _ ↦ true, by decide⟩
  have h0 : (∏ ω : PuncturedCube (Fin 2),
      signConj (weightOdd ω.1) (if -ψ = ψ then (1 : ℂ) else 0)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ω₀) (by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg]; cases weightOdd ω₀.1 <;> simp)
  rw [h0, show (∏ ω : PuncturedCube (Fin 2),
    signConj (weightOdd ω.1) (if ψ = ψ then (1 : ℂ) else 0)) = 1 by simp]; exact zero_ne_one
/-- Counterexample on $G = \mathbb{Z}/3\mathbb{Z}$, $A = \mathrm{Fin}\,2$, $l = 1$ showing
$(\dot{\mathcal{D}}_0\mathcal{P}^{2,1}(G))^{\perp_{\mathrm{sign}}} \neq
\dot{\mathcal{D}}_0\mathcal{P}^{2,0}(\widehat{G})$. -/
theorem line_887_punctured_dual_counterexample :
    signedDualSubgroup (puncturedWeightOdd (A := Fin 2))
        (puncturedCornerDefect (Fin 2) 0 1 (ZMod 3)) ≠
      puncturedCornerDefect (Fin 2) 0 0 (AddChar (ZMod 3) ℂ) := by
  obtain ⟨ψ, hψ, _⟩ := exists_nontrivial_char_zmod3; intro heq
  rw [signedDualSubgroup_puncturedCornerDefect (by omega : (0 : ℤ) ≤ 1),
    Fintype.card_fin, show ((2 : ℕ) : ℤ) - 1 - 1 = 0 from rfl] at heq
  have hmem : punctureCube (fun _ : Fin 2 → Bool ↦ ψ) ∈
      puncturedHigherDegreeCube (Fin 2) 0 (AddChar (ZMod 3) ℂ) :=
    (mem_puncturedHigherDegreeCube_iff 0 _).mpr
      ⟨fun _ ↦ ψ, (mem_higherDegreeCube_zero_iff _).mpr ⟨ψ, rfl⟩, rfl⟩
  rw [heq, mem_puncturedCornerDefect_iff, cornerDefect_zero_zero] at hmem
  obtain ⟨r, hr, hreq⟩ := hmem; rw [AddSubgroup.mem_bot] at hr; subst hr
  have h0 := congrFun hreq ⟨fun _ ↦ true, by decide⟩; simp at h0; exact hψ h0.symm
/-- Non-vacuity check on $G = \mathbb{Z}/3\mathbb{Z}$, $A = \mathrm{Fin}\,3$, $l = 1$ with
$F'_\omega = \mathbf{1}_{\{0\}}$, verifying degree-$1$ defects of size $27$ and non-zero
convolutions satisfying $\widehat{\dot{K}_{3,1}(F')}(-\chi_0) =
\dot{K}_{3,1}(\widehat{F}')(\chi_0)$. -/
theorem cornerConv_fin_three_zmod3_nonvacuous :
    let F' : PuncturedCube (Fin 3) → ZMod 3 → ℂ := fun _ x ↦ if x = 0 then 1 else 0
    Nat.card (cornerDefect (Fin 3) 0 1 (ZMod 3)) = 27 ∧
      Nat.card (cornerDefect (Fin 3) 0 1 (AddChar (ZMod 3) ℂ)) = 27 ∧
      cornerConv (A := Fin 3) 1 F' ≠ 0 ∧
      dualCornerConv (A := Fin 3) 1 (fourierPuncturedCube F') ≠ 0 ∧
      ∀ χ₀ : AddChar (ZMod 3) ℂ, fourierCoeff (cornerConv (A := Fin 3) 1 F') (-χ₀) =
        dualCornerConv (A := Fin 3) 1 (fourierPuncturedCube F') χ₀ := by
  intro F'
  have hcard (H : Type) [AddCommGroup H] [Fintype H] (hH : Fintype.card H = 3) :
      Nat.card (cornerDefect (Fin 3) 0 1 H) = 27 := by
    rw [Nat.card_congr (originParallelepipedEquiv (Fin 3) H).symm.toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_fun, hH, Fintype.card_fin]; norm_num
  have hconv_ne : cornerConv (A := Fin 3) 1 F' ≠ 0 := by
    intro h0; have heval := congrFun h0 0
    rw [cornerConv_one_eq_expect_parallelepiped, Fintype.expect_eq_sum_div_card,
      Fintype.card_fun, ZMod.card 3, Fintype.card_fin,
      Fintype.sum_eq_single (0 : Fin 3 → ZMod 3)] at heval
    · dsimp only [F', Pi.zero_apply] at heval
      simp only [ite_self, Finset.sum_const_zero, add_zero, ↓reduceIte, signConj_one,
        Finset.prod_const_one] at heval; norm_num at heval
    · intro h hh
      have hex : ∃ i : Fin 3, h i ≠ 0 := by
        by_contra hall; push Not at hall; exact hh (funext hall)
      obtain ⟨i, hi⟩ := hex
      let ω_i : PuncturedCube (Fin 3) :=
        ⟨fun j ↦ decide (j = i), fun hc ↦ by simpa using congrFun hc i⟩
      refine Finset.prod_eq_zero (Finset.mem_univ ω_i) ?_
      rw [show (0 : ZMod 3) + (∑ a : Fin 3, if ω_i.1 a then h a else 0) = h i by simp [ω_i],
        show F' ω_i (h i) = 0 from ite_eq_right_iff.mpr fun hiz ↦ absurd hiz hi]
      cases weightOdd ω_i.1 <;> simp
  have hdual_ne : dualCornerConv (A := Fin 3) 1 (fourierPuncturedCube F') ≠ 0 := by
    intro hd0; apply hconv_ne; ext x
    rw [cornerConv_eq_sum_dualCornerConv_mul_neg_char (by omega)
      (by rw [Fintype.card_fin]; omega) F' x, Fintype.card_fin,
      show ((3 : ℕ) : ℤ) - 1 - 1 = 1 from rfl, hd0]; simp
  refine ⟨hcard (ZMod 3) (ZMod.card 3),
    hcard (AddChar (ZMod 3) ℂ) (by rw [AddChar.card_eq, ZMod.card 3]), hconv_ne, hdual_ne,
    fun χ₀ ↦ ?_⟩
  simpa using fourierCoeff_cornerConv_neg (A := Fin 3) (l := 1) (by omega)
    (by rw [Fintype.card_fin]; omega) F' χ₀

end Papers.arxiv_2508_08968
