module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kojin, Shuhei Kuwahara, Michio Seto,
   "Indefinite structure of the Bergman kernel on the open unit disk", arXiv:2508.17698 (v1),
   https://arxiv.org/abs/2508.17698v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17698.InvariantDistance

/-!
# Birational Self-Maps of the Indefinite Hyperbolic Ball

Formalizes Section 3 of Kenta Kojin, Shuhei Kuwahara, and Michio Seto, *Indefinite structure of
the Bergman kernel on the open unit disk* (`arXiv:2508.17698v1`,
`seto_20250822_arxiv.tex`, lines 336–492), together with the
$\sharp$-unitary intertwining matrix $U_w$ for $\varphi_{\Phi(w)} \circ \Phi$:

- Idempotence, $\mathcal{K}$-self-adjointness, and $\mathcal{K}$-orthogonality of `biratProj`
  ($P_{\mathbf{a}}$) and `biratCompProj` ($Q_{\mathbf{a}}$), nonneutrality of $\Phi(w)$ for nonzero
  $w \in \mathbb{D}$, and `rudinPhi (phiMap w) = biratMap (phiMap w)` across all $w \in \mathbb{D}$.
- Full theory of `rudinPhi` and `biratMap` on `omegaSlit` ($\Omega_{\mathbf{a}}$): evaluation at
  $\mathbf{0}$ and $\mathbf{a}$, two-point, diagonal, and mixed $\mathcal{K}$-inner product defect
  identities, involution and self-equivalences on $\Omega_{\mathbf{a}}$, $\sharp$-unitary
  equivariance $T \varphi_{\mathbf{a}} T^\sharp = \varphi_{T\mathbf{a}}$, and
  $\rho(z, w)^2 = \langle \varphi_{\Phi(w)}(\Phi(z)),
  \varphi_{\Phi(w)}(\Phi(z)) \rangle_{\mathcal{K}}$ on $\mathbb{D}$.
- Explicit $\sharp$-unitary involution matrix `phiIntertwineMatrix` ($U_w$) intertwining
  $\varphi_{\Phi(w)}(\Phi(z)) = U_w \Phi\!\left(\frac{w - z}{1 - \overline{w} z}\right)$ on
  $\mathbb{D}$.
- Composition of birational self-maps up to $\sharp$-unitary transformation: a counterexample
  (`neutralDefectVecA`, `neutralDefectVecB`) refuting the unguarded literal `biratMap` claim when
  $\varphi_{\mathbf{a}}(\mathbf{b})$ is a nonzero neutral vector, the unconditional theorem
  `exists_isKSharpUnitary_rudinPhi_comp` for `rudinPhi`, and the sharp repaired theorem
  `exists_isKSharpUnitary_biratMap_comp` for `biratMap`.

## Main declarations

* `biratProj_biratProj`, `biratCompProj_biratCompProj`,
  `kInner_biratProj_left`, `kInner_biratProj_biratCompProj`,
  `rudinPhi_phiMap_eq_biratMap`, `one_sub_kInner_rudinPhi`,
  `one_sub_kInner_biratMap`, `one_sub_kInner_biratMap_left`,
  `rudinPhi_rudinPhi`, `biratMap_biratMap`,
  `rudinPhiEquiv`, `biratMapEquiv`,
  `mulVec_rudinPhi_kSharp`, `mulVec_biratMap_kSharp`,
  `bergmanDist_sq_eq_kInner_biratMap_phiMap`.
* `phiIntertwineMatrix`, `isKSharpUnitary_phiIntertwineMatrix`,
  `biratMap_phiMap_eq_phiIntertwineMatrix_mulVec`.
* `not_exists_isKSharpUnitary_biratMap_comp_neutralDefect`,
  `exists_isKSharpUnitary_rudinPhi_comp`,
  `exists_isKSharpUnitary_biratMap_comp`.

## Source correspondence

* Section 3, lines 348–360: `biratProj_biratProj`, `biratCompProj_biratCompProj`,
  `kInner_biratProj_left`, `kInner_biratCompProj_left`, `kInner_biratProj_biratCompProj`,
  `phiMap_not_isKNeutral_of_ne_zero`, `rudinPhi_phiMap_eq_biratMap`.
* Section 3, lines 367–414 & : `rudinPhi_apply_zero`, `rudinPhi_apply_self`,
  `biratMap_apply_zero`, `biratMap_apply_self`, `one_sub_kInner_rudinPhi`,
  `one_sub_kInner_biratMap`, `one_sub_kInner_rudinPhi_self`, `one_sub_kInner_biratMap_self`,
  `kInner_rudinPhi_self_right`, `one_sub_kInner_rudinPhi_left`, `one_sub_kInner_biratMap_left`,
  `rudinPhi_mem_omegaSlit`, `rudinPhi_rudinPhi`, `biratMap_mem_omegaSlit`, `biratMap_biratMap`,
  `rudinPhiEquiv`, `biratMapEquiv`, `mulVec_rudinPhi_kSharp`, `mulVec_biratMap_kSharp`,
  `bergmanDist_sq_eq_kInner_biratMap_phiMap`, `bergmanDist_sq_eq_re_kInner_biratMap_phiMap`.
* Section 3, lines 419–478 & :
  `not_exists_isKSharpUnitary_biratMap_comp_neutralDefect`,
  `exists_isKSharpUnitary_rudinPhi_comp`, `exists_isKSharpUnitary_biratMap_comp`.

## Formalization Notes

In  (`seto_20250822_arxiv.tex`, lines 419–423, `arXiv:2508.17698v1`), literal
`biratMap` requires $\varphi_{\mathbf{a}}(\mathbf{b})$ to be nonneutral or $\mathbf{0}$: for
$\mathbf{a} = (1/2, 0)^\top \in \Omega$ and $\mathbf{b} = (-1, -\sqrt{3})^\top \in
\Omega_{\mathbf{a}}$, both are nonneutral yet $\varphi_{\mathbf{a}}(\mathbf{b}) = (1, 1)^\top$ is a
nonzero neutral vector where literal `biratMap` admits no $\sharp$-unitary matrix $T$ satisfying
$\varphi_{\mathbf{b}} \circ \varphi_{\mathbf{a}} = T \varphi_{\varphi_{\mathbf{a}}(\mathbf{b})}$
(`not_exists_isKSharpUnitary_biratMap_comp_neutralDefect`). Rudin's formula `rudinPhi` satisfies
the composition law unconditionally (`exists_isKSharpUnitary_rudinPhi_comp`), and literal `biratMap`
satisfies it under `¬ IsKNeutral (biratMap a b) ∨ biratMap a b = 0`
(`exists_isKSharpUnitary_biratMap_comp`).
-/

public section

noncomputable section

open Complex Metric Set
open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2508_17698

/-! ### Projections $P_{\mathbf{a}}$, $Q_{\mathbf{a}}$, and Nonneutrality of $\Phi(w)$ -/

private lemma biratProj_sub (a u v : Fin 2 → ℂ) :
    biratProj a (u - v) = biratProj a u - biratProj a v := by
  by_cases ha : IsKNeutral a
  · simp [biratProj_apply_of_neutral ha]
  · rw [biratProj_apply_of_not_neutral ha, biratProj_apply_of_not_neutral ha,
      biratProj_apply_of_not_neutral ha, kInner_sub_left, sub_div, sub_smul]

/-- The projection $P_{\mathbf{a}}$ (`biratProj a`) is idempotent on $\mathbb{C}^2$. -/
@[simp, grind =]
theorem biratProj_biratProj (a z : Fin 2 → ℂ) : biratProj a (biratProj a z) = biratProj a z := by
  by_cases ha : IsKNeutral a
  · simp [biratProj_apply_of_neutral ha]
  · have hkaa : kInner a a ≠ 0 := fun h ↦ ha ((isKNeutral_def a).mpr h)
    rw [biratProj_apply_of_not_neutral ha, biratProj_apply_of_not_neutral ha,
      kInner_smul_left, div_mul_cancel₀ _ hkaa]

@[simp, grind =]
theorem biratProj_biratCompProj (a z : Fin 2 → ℂ) : biratProj a (biratCompProj a z) = 0 := by
  rw [biratCompProj_def, biratProj_sub, biratProj_biratProj, sub_self]

@[simp, grind =]
theorem biratCompProj_biratProj (a z : Fin 2 → ℂ) : biratCompProj a (biratProj a z) = 0 := by
  rw [biratCompProj_def, biratProj_biratProj, sub_self]

/-- The complementary projection $Q_{\mathbf{a}} = I - P_{\mathbf{a}}$ (`biratCompProj a`) is
idempotent on $\mathbb{C}^2$. -/
@[simp, grind =]
theorem biratCompProj_biratCompProj (a z : Fin 2 → ℂ) :
    biratCompProj a (biratCompProj a z) = biratCompProj a z := by
  rw [biratCompProj_def, biratProj_biratCompProj, sub_zero]

/-- Self-adjointness of $P_{\mathbf{a}}$ (`biratProj a`) with respect to `kInner`. -/
theorem kInner_biratProj_left (a u v : Fin 2 → ℂ) :
    kInner (biratProj a u) v = kInner u (biratProj a v) := by
  by_cases ha : IsKNeutral a
  · simp [biratProj_apply_of_neutral ha]
  · rw [biratProj_apply_of_not_neutral ha, biratProj_apply_of_not_neutral ha,
      kInner_smul_left, kInner_smul_right, map_div₀, kInner_conj_symm v a, kInner_conj_symm a a]
    ring

/-- Self-adjointness of $Q_{\mathbf{a}}$ (`biratCompProj a`) with respect to `kInner`. -/
theorem kInner_biratCompProj_left (a u v : Fin 2 → ℂ) :
    kInner (biratCompProj a u) v = kInner u (biratCompProj a v) := by
  rw [biratCompProj_def, biratCompProj_def, kInner_sub_left, kInner_sub_right,
    kInner_biratProj_left]

/-- Orthogonality of $P_{\mathbf{a}}$ and $Q_{\mathbf{a}}$ with respect to `kInner`. -/
@[simp, grind =]
theorem kInner_biratProj_biratCompProj (a u v : Fin 2 → ℂ) :
    kInner (biratProj a u) (biratCompProj a v) = 0 := by
  rw [← kInner_biratCompProj_left, biratCompProj_biratProj, kInner_zero_left]

@[simp, grind =]
theorem kInner_biratCompProj_biratProj (a u v : Fin 2 → ℂ) :
    kInner (biratCompProj a u) (biratProj a v) = 0 := by
  rw [kInner_biratCompProj_left, biratCompProj_biratProj, kInner_zero_right]

/-- For every nonzero $w \in \mathbb{D}$, $\Phi(w)$ is nonneutral in $\mathcal{K}$. -/
theorem phiMap_not_isKNeutral_of_ne_zero {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hw0 : w ≠ 0) :
    ¬ IsKNeutral (phiMap w) := by
  rw [isKNeutral_iff_re]
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have heq := congrArg Complex.re (one_sub_kInner_phiMap_self w)
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at heq
  have hre : (kInner (phiMap w) (phiMap w)).re = ‖w‖ ^ 2 * (2 - ‖w‖ ^ 2) := by linarith
  rw [hre]
  exact (mul_pos (sq_pos_of_pos hw_pos) (by nlinarith)).ne'

/-- For every $w \in \mathbb{D}$, either $\Phi(w)$ is nonneutral or $\Phi(w) = \mathbf{0}$. -/
theorem phiMap_not_isKNeutral_or_eq_zero {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ¬ IsKNeutral (phiMap w) ∨ phiMap w = 0 := by
  by_cases hw0 : w = 0
  · exact Or.inr (by rw [hw0, phiMap_zero])
  · exact Or.inl (phiMap_not_isKNeutral_of_ne_zero hw hw0)

/-- For every $w \in \mathbb{D}$, `rudinPhi (phiMap w)` coincides identically with
`biratMap (phiMap w)`. -/
theorem rudinPhi_phiMap_eq_biratMap {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (z : Fin 2 → ℂ) :
    rudinPhi (phiMap w) z = biratMap (phiMap w) z :=
  rudinPhi_eq_biratMap (phiMap_mem_omegaBall hw) (phiMap_not_isKNeutral_or_eq_zero hw) z

/-! ### Algebraic, Involutive, Equivariance, and Distance Identities for $\varphi_{\mathbf{a}}$ -/

private lemma one_sub_kInner_self_ne_zero {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) :
    1 - kInner a a ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
  exact (mem_omegaBall_iff.mp ha).ne (by linarith)

private lemma one_sub_kInner_conj (u v : Fin 2 → ℂ) :
    conj (1 - kInner u v) = 1 - kInner v u := by
  rw [map_sub, map_one, kInner_conj_symm]

private lemma one_sub_kInner_right_ne_zero {a w : Fin 2 → ℂ} (hwa : kInner w a ≠ 1) :
    1 - kInner a w ≠ 0 := by
  rw [← one_sub_kInner_conj w a]
  exact (RingHom.injective (starRingEnd ℂ)).ne_iff' (map_zero _) |>.mpr (sub_ne_zero.mpr hwa.symm)

private lemma ofReal_norm_sq_one_sub_ne_zero {u v : Fin 2 → ℂ} (h : 1 - kInner u v ≠ 0) :
    ((‖1 - kInner u v‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr h)).ne'

/-- `rudinPhi a` sends the origin $\mathbf{0}$ to $\mathbf{a}$. -/
@[simp, grind =]
theorem rudinPhi_apply_zero (a : Fin 2 → ℂ) : rudinPhi a 0 = a := by simp [rudinPhi_def]

/-- For every $\mathbf{a} \in \Omega$, `rudinPhi a` sends $\mathbf{a}$ to $\mathbf{0}$. -/
theorem rudinPhi_apply_self {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) : rudinPhi a a = 0 := by
  have h1s : (1 : ℂ) + (sParam a : ℂ) ≠ 0 := one_add_sParam_ne_zero a
  have hkaa : kInner a a = (1 - (sParam a : ℂ)) * (1 + (sParam a : ℂ)) := by
    linear_combination sParam_sq_complex_of_mem_omegaBall ha
  have hdiv : kInner a a / (1 + (sParam a : ℂ)) = 1 - (sParam a : ℂ) := by
    rw [hkaa, mul_div_cancel_right₀ _ h1s]
  rw [rudinPhi_def, hdiv]
  ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]; ring

/-- For nonneutral $\mathbf{a} \in \Omega$, `biratMap a` sends $\mathbf{0}$ to $\mathbf{a}$. -/
theorem biratMap_apply_zero {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a) :
    biratMap a 0 = a := by
  rw [← rudinPhi_eq_biratMap ha (Or.inl hna), rudinPhi_apply_zero]

/-- For nonneutral $\mathbf{a} \in \Omega$, `biratMap a` sends $\mathbf{a}$ to $\mathbf{0}$. -/
theorem biratMap_apply_self {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a) :
    biratMap a a = 0 := by
  rw [← rudinPhi_eq_biratMap ha (Or.inl hna), rudinPhi_apply_self ha]

/-- Two-point $\mathcal{K}$-inner product defect identity for `rudinPhi` at any $\mathbf{a} \in
\Omega$ and $\mathbf{z}, \mathbf{w} \in \mathbb{C}^2$ avoiding
$\langle \cdot, \mathbf{a} \rangle_{\mathcal{K}} = 1$. -/
theorem one_sub_kInner_rudinPhi_of_ne_one {a z w : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hza : kInner z a ≠ 1) (hwa : kInner w a ≠ 1) :
    1 - kInner (rudinPhi a z) (rudinPhi a w) =
      ((1 - kInner a a) / ((1 - kInner z a) * (1 - kInner a w))) * (1 - kInner z w) := by
  have h1s : (1 : ℂ) + (sParam a : ℂ) ≠ 0 := one_add_sParam_ne_zero a
  have h1za : 1 - kInner z a ≠ 0 := sub_ne_zero.mpr hza.symm
  have h1aw : 1 - kInner a w ≠ 0 := one_sub_kInner_right_ne_zero hwa
  have hs : kInner a a = 1 - (sParam a : ℂ) ^ 2 := by
    linear_combination sParam_sq_complex_of_mem_omegaBall ha
  rw [rudinPhi_def, rudinPhi_def, kInner_smul_left, kInner_smul_right,
    map_inv₀, map_sub, map_one, kInner_conj_symm w a]
  simp only [kInner_sub_left, kInner_sub_right, kInner_smul_left, kInner_smul_right,
    map_div₀, map_add, map_one, Complex.conj_ofReal, kInner_conj_symm w a]
  rw [hs]
  field_simp [h1s, h1za, h1aw]
  ring

/-- Two-point $\mathcal{K}$-inner product defect identity for `rudinPhi` on
$\Omega_{\mathbf{a}}$. -/
theorem one_sub_kInner_rudinPhi {a z w : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hz : z ∈ omegaSlit a) (hw : w ∈ omegaSlit a) :
    1 - kInner (rudinPhi a z) (rudinPhi a w) =
      ((1 - kInner a a) / ((1 - kInner z a) * (1 - kInner a w))) * (1 - kInner z w) :=
  one_sub_kInner_rudinPhi_of_ne_one ha (mem_omegaSlit_iff.mp hz).2 (mem_omegaSlit_iff.mp hw).2

/-- Two-point $\mathcal{K}$-inner product defect identity for `biratMap` at nonneutral
$\mathbf{a} \in \Omega$ and $\mathbf{z}, \mathbf{w} \in \Omega_{\mathbf{a}}$. -/
theorem one_sub_kInner_biratMap {a z w : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a) (hz : z ∈ omegaSlit a) (hw : w ∈ omegaSlit a) :
    1 - kInner (biratMap a z) (biratMap a w) =
      ((1 - kInner a a) / ((1 - kInner z a) * (1 - kInner a w))) * (1 - kInner z w) := by
  rw [← rudinPhi_eq_biratMap ha (Or.inl hna), ← rudinPhi_eq_biratMap ha (Or.inl hna)]
  exact one_sub_kInner_rudinPhi ha hz hw

/-- Diagonal $\mathcal{K}$-inner product defect identity for `rudinPhi` whenever
$\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}} \neq 1$. -/
theorem one_sub_kInner_rudinPhi_self_of_ne_one {a z : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hza : kInner z a ≠ 1) :
    1 - kInner (rudinPhi a z) (rudinPhi a z) =
      ((1 - kInner a a) / ((‖1 - kInner z a‖ ^ 2 : ℝ) : ℂ)) * (1 - kInner z z) := by
  rw [one_sub_kInner_rudinPhi_of_ne_one ha hza hza, ← one_sub_kInner_conj z a,
    Complex.mul_conj', ← Complex.ofReal_pow]

/-- Diagonal $\mathcal{K}$-inner product defect identity for `rudinPhi` on $\Omega_{\mathbf{a}}$. -/
theorem one_sub_kInner_rudinPhi_self {a z : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hz : z ∈ omegaSlit a) :
    1 - kInner (rudinPhi a z) (rudinPhi a z) =
      ((1 - kInner a a) / ((‖1 - kInner z a‖ ^ 2 : ℝ) : ℂ)) * (1 - kInner z z) :=
  one_sub_kInner_rudinPhi_self_of_ne_one ha (mem_omegaSlit_iff.mp hz).2

/-- Diagonal $\mathcal{K}$-inner product defect identity for `biratMap` at nonneutral
$\mathbf{a} \in \Omega$ and $\mathbf{z} \in \Omega_{\mathbf{a}}$. -/
theorem one_sub_kInner_biratMap_self {a z : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a) (hz : z ∈ omegaSlit a) :
    1 - kInner (biratMap a z) (biratMap a z) =
      ((1 - kInner a a) / ((‖1 - kInner z a‖ ^ 2 : ℝ) : ℂ)) * (1 - kInner z z) := by
  rw [← rudinPhi_eq_biratMap ha (Or.inl hna)]
  exact one_sub_kInner_rudinPhi_self ha hz

/-- Right-basepoint defect identity
$1 - \langle \widehat{\varphi}_{\mathbf{a}}(\mathbf{z}), \mathbf{a} \rangle_{\mathcal{K}} =
\frac{1 - \langle \mathbf{a}, \mathbf{a} \rangle_{\mathcal{K}}}
{1 - \langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}}}$. -/
theorem one_sub_kInner_rudinPhi_self_right {a z : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hza : kInner z a ≠ 1) :
    1 - kInner (rudinPhi a z) a = (1 - kInner a a) / (1 - kInner z a) := by
  simpa using one_sub_kInner_rudinPhi_of_ne_one ha hza (z := z) (w := 0) (by simp)

/-- Explicit evaluation of $\langle \widehat{\varphi}_{\mathbf{a}}(\mathbf{z}),
\mathbf{a} \rangle_{\mathcal{K}} =
\frac{\langle \mathbf{a}, \mathbf{a} \rangle_{\mathcal{K}} -
\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}}}
{1 - \langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}}}$. -/
theorem kInner_rudinPhi_self_right {a z : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hza : kInner z a ≠ 1) :
    kInner (rudinPhi a z) a = (kInner a a - kInner z a) / (1 - kInner z a) := by
  have h1za : 1 - kInner z a ≠ 0 := sub_ne_zero.mpr hza.symm
  have h : kInner (rudinPhi a z) a = 1 - (1 - kInner a a) / (1 - kInner z a) := by
    linear_combination -(one_sub_kInner_rudinPhi_self_right ha hza)
  rw [h]; field_simp [h1za]; ring

/-- Explicit evaluation of $\langle \varphi_{\mathbf{a}}(\mathbf{z}),
\mathbf{a} \rangle_{\mathcal{K}}$ for nonneutral $\mathbf{a} \in \Omega$. -/
theorem kInner_biratMap_self_right {a z : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a) (hza : kInner z a ≠ 1) :
    kInner (biratMap a z) a = (kInner a a - kInner z a) / (1 - kInner z a) := by
  rw [← rudinPhi_eq_biratMap ha (Or.inl hna)]
  exact kInner_rudinPhi_self_right ha hza

/-- Left-basepoint defect identity
$1 - \langle \mathbf{a}, \widehat{\varphi}_{\mathbf{a}}(\mathbf{w}) \rangle_{\mathcal{K}} =
\frac{1 - \langle \mathbf{a}, \mathbf{a} \rangle_{\mathcal{K}}}
{1 - \langle \mathbf{a}, \mathbf{w} \rangle_{\mathcal{K}}}$. -/
theorem one_sub_kInner_self_rudinPhi {a w : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hwa : kInner w a ≠ 1) :
    1 - kInner a (rudinPhi a w) = (1 - kInner a a) / (1 - kInner a w) := by
  simpa using one_sub_kInner_rudinPhi_of_ne_one ha (z := 0) (w := w) (by simp) hwa

/-- `rudinPhi a` preserves the punctured hyperbolic ball $\Omega_{\mathbf{a}}$ for every
$\mathbf{a} \in \Omega$. -/
theorem rudinPhi_mem_omegaSlit {a z : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hz : z ∈ omegaSlit a) : rudinPhi a z ∈ omegaSlit a := by
  obtain ⟨hz_ball, hza⟩ := mem_omegaSlit_iff.mp hz
  refine mem_omegaSlit_iff.mpr ⟨?_, fun h1 ↦ ?_⟩
  · have ha_pos : 0 < 1 - (kInner a a).re := sub_pos.mpr (mem_omegaBall_iff.mp ha)
    have hz_pos : 0 < 1 - (kInner z z).re := sub_pos.mpr (mem_omegaBall_iff.mp hz_ball)
    have hden_pos : 0 < ‖1 - kInner z a‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hza.symm))
    have hself := one_sub_kInner_rudinPhi_self_of_ne_one ha hza
    have hrhs : ((1 - kInner a a) / ((‖1 - kInner z a‖ ^ 2 : ℝ) : ℂ)) * (1 - kInner z z) =
        (((1 - (kInner a a).re) / ‖1 - kInner z a‖ ^ 2 * (1 - (kInner z z).re) : ℝ) : ℂ) := by
      push_cast
      rw [← kInner_self_eq_coe_re a, ← kInner_self_eq_coe_re z]
    rw [hrhs] at hself
    have hre := congrArg Complex.re hself
    rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
    have hprod_pos : 0 < (1 - (kInner a a).re) / ‖1 - kInner z a‖ ^ 2 * (1 - (kInner z z).re) :=
      mul_pos (div_pos ha_pos hden_pos) hz_pos
    rw [mem_omegaBall_iff]; linarith
  · have hsub : 1 - kInner (rudinPhi a z) a = 0 := by rw [h1, sub_self]
    rw [one_sub_kInner_rudinPhi_self_right ha hza] at hsub
    exact div_ne_zero (one_sub_kInner_self_ne_zero ha) (sub_ne_zero.mpr hza.symm) hsub

/-- Involution law for `rudinPhi`: for $\mathbf{a} \in \Omega$ and any $\mathbf{z} \in \mathbb{C}^2$
with $\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}} \neq 1$,
$\widehat{\varphi}_{\mathbf{a}}(\widehat{\varphi}_{\mathbf{a}}(\mathbf{z})) = \mathbf{z}$. -/
theorem rudinPhi_rudinPhi {a z : Fin 2 → ℂ} (ha : a ∈ omegaBall) (hza : kInner z a ≠ 1) :
    rudinPhi a (rudinPhi a z) = z := by
  have hs_ne : (sParam a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sParam_pos_of_mem_omegaBall ha).ne'
  have h1s : (1 : ℂ) + (sParam a : ℂ) ≠ 0 := one_add_sParam_ne_zero a
  have h1za : 1 - kInner z a ≠ 0 := sub_ne_zero.mpr hza.symm
  have hs_sq : 1 - kInner a a = (sParam a : ℂ) ^ 2 := (sParam_sq_complex_of_mem_omegaBall ha).symm
  have hkaa : kInner a a = 1 - (sParam a : ℂ) ^ 2 := by linear_combination -hs_sq
  have h1wa : 1 - kInner (rudinPhi a z) a = (sParam a : ℂ) ^ 2 / (1 - kInner z a) := by
    rw [one_sub_kInner_rudinPhi_self_right ha hza, hs_sq]
  have hwa : kInner (rudinPhi a z) a =
      (1 - (sParam a : ℂ) ^ 2 - kInner z a) / (1 - kInner z a) := by
    rw [kInner_rudinPhi_self_right ha hza, hkaa]
  conv_lhs => rw [rudinPhi_def]
  rw [h1wa, hwa, rudinPhi_def]
  ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp [hs_ne, h1s, h1za]; ring

/-- Mixed two-point defect identity for `rudinPhi` whenever
$\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}} \neq 1$ and
$\langle \mathbf{w}, \mathbf{a} \rangle_{\mathcal{K}} \neq 1$. -/
theorem one_sub_kInner_rudinPhi_left_of_ne_one {a z w : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hza : kInner z a ≠ 1) (hwa : kInner w a ≠ 1) :
    1 - kInner (rudinPhi a z) w =
      ((1 - kInner a w) / (1 - kInner z a)) * (1 - kInner z (rudinPhi a w)) := by
  have h1aa : 1 - kInner a a ≠ 0 := one_sub_kInner_self_ne_zero ha
  have h1za : 1 - kInner z a ≠ 0 := sub_ne_zero.mpr hza.symm
  have h1aw : 1 - kInner a w ≠ 0 := one_sub_kInner_right_ne_zero hwa
  have hw'a : kInner (rudinPhi a w) a ≠ 1 := fun h1 ↦ by
    have hsub : 1 - kInner (rudinPhi a w) a = 0 := by rw [h1, sub_self]
    rw [one_sub_kInner_rudinPhi_self_right ha hwa] at hsub
    exact div_ne_zero h1aa (sub_ne_zero.mpr hwa.symm) hsub
  calc
    1 - kInner (rudinPhi a z) w
        = 1 - kInner (rudinPhi a z) (rudinPhi a (rudinPhi a w)) := by rw [rudinPhi_rudinPhi ha hwa]
    _ = ((1 - kInner a a) / ((1 - kInner z a) * (1 - kInner a (rudinPhi a w)))) *
          (1 - kInner z (rudinPhi a w)) := one_sub_kInner_rudinPhi_of_ne_one ha hza hw'a
    _ = ((1 - kInner a w) / (1 - kInner z a)) * (1 - kInner z (rudinPhi a w)) := by
          rw [one_sub_kInner_self_rudinPhi ha hwa]; field_simp [h1aa, h1za, h1aw]

/-- Mixed two-point defect identity for `rudinPhi` on $\Omega_{\mathbf{a}}$. -/
theorem one_sub_kInner_rudinPhi_left {a z w : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hz : z ∈ omegaSlit a) (hw : w ∈ omegaSlit a) :
    1 - kInner (rudinPhi a z) w =
      ((1 - kInner a w) / (1 - kInner z a)) * (1 - kInner z (rudinPhi a w)) :=
  one_sub_kInner_rudinPhi_left_of_ne_one ha
    (mem_omegaSlit_iff.mp hz).2 (mem_omegaSlit_iff.mp hw).2

/-- Mixed two-point defect identity for `biratMap` at nonneutral $\mathbf{a} \in \Omega$ and
$\mathbf{z}, \mathbf{w} \in \Omega_{\mathbf{a}}$. -/
theorem one_sub_kInner_biratMap_left {a z w : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a) (hz : z ∈ omegaSlit a) (hw : w ∈ omegaSlit a) :
    1 - kInner (biratMap a z) w =
      ((1 - kInner a w) / (1 - kInner z a)) * (1 - kInner z (biratMap a w)) := by
  rw [← rudinPhi_eq_biratMap ha (Or.inl hna), ← rudinPhi_eq_biratMap ha (Or.inl hna)]
  exact one_sub_kInner_rudinPhi_left ha hz hw

/-- For nonneutral $\mathbf{a} \in \Omega$, `biratMap a` maps $\Omega_{\mathbf{a}}$ into itself. -/
theorem biratMap_mem_omegaSlit {a z : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a) (hz : z ∈ omegaSlit a) :
    biratMap a z ∈ omegaSlit a := by
  rw [← rudinPhi_eq_biratMap ha (Or.inl hna)]
  exact rudinPhi_mem_omegaSlit ha hz

/-- Involution law $\varphi_{\mathbf{a}}(\varphi_{\mathbf{a}}(\mathbf{z})) = \mathbf{z}$ for
nonneutral $\mathbf{a} \in \Omega$ and $\mathbf{z} \in \Omega_{\mathbf{a}}$. -/
theorem biratMap_biratMap {a z : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a) (hz : z ∈ omegaSlit a) :
    biratMap a (biratMap a z) = z := by
  rw [← rudinPhi_eq_biratMap ha (Or.inl hna), ← rudinPhi_eq_biratMap ha (Or.inl hna)]
  exact rudinPhi_rudinPhi ha (mem_omegaSlit_iff.mp hz).2

/-- Bundled involutive self-equivalence of $\Omega_{\mathbf{a}}$ induced by `rudinPhi a` for any
$\mathbf{a} \in \Omega$. -/
def rudinPhiEquiv {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) : omegaSlit a ≃ omegaSlit a where
  toFun z := ⟨rudinPhi a z.1, rudinPhi_mem_omegaSlit ha z.2⟩
  invFun z := ⟨rudinPhi a z.1, rudinPhi_mem_omegaSlit ha z.2⟩
  left_inv z := Subtype.ext (rudinPhi_rudinPhi ha (mem_omegaSlit_iff.mp z.2).2)
  right_inv z := Subtype.ext (rudinPhi_rudinPhi ha (mem_omegaSlit_iff.mp z.2).2)

/-- Definitional expansion of `rudinPhiEquiv`. -/
theorem rudinPhiEquiv_def {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) (z : omegaSlit a) :
    rudinPhiEquiv ha z = ⟨rudinPhi a z.1, rudinPhi_mem_omegaSlit ha z.2⟩ := by rfl

@[simp, grind =]
theorem rudinPhiEquiv_apply {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) (z : omegaSlit a) :
    (rudinPhiEquiv ha z : Fin 2 → ℂ) = rudinPhi a z.1 := by rfl

@[simp, grind =]
theorem rudinPhiEquiv_symm_apply {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) (z : omegaSlit a) :
    ((rudinPhiEquiv ha).symm z : Fin 2 → ℂ) = rudinPhi a z.1 := by rfl

/-- `rudinPhiEquiv` equals its own inverse. -/
theorem rudinPhiEquiv_symm {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) :
    (rudinPhiEquiv ha).symm = rudinPhiEquiv ha := by rfl

/-- Bundled involutive self-equivalence of $\Omega_{\mathbf{a}}$ induced by `biratMap a` for any
nonneutral $\mathbf{a} \in \Omega$. -/
def biratMapEquiv {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a) :
    omegaSlit a ≃ omegaSlit a where
  toFun z := ⟨biratMap a z.1, biratMap_mem_omegaSlit ha hna z.2⟩
  invFun z := ⟨biratMap a z.1, biratMap_mem_omegaSlit ha hna z.2⟩
  left_inv z := Subtype.ext (biratMap_biratMap ha hna z.2)
  right_inv z := Subtype.ext (biratMap_biratMap ha hna z.2)

/-- Definitional expansion of `biratMapEquiv`. -/
theorem biratMapEquiv_def {a : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a) (z : omegaSlit a) :
    biratMapEquiv ha hna z = ⟨biratMap a z.1, biratMap_mem_omegaSlit ha hna z.2⟩ := by rfl

@[simp, grind =]
theorem biratMapEquiv_apply {a : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a) (z : omegaSlit a) :
    (biratMapEquiv ha hna z : Fin 2 → ℂ) = biratMap a z.1 := by rfl

@[simp, grind =]
theorem biratMapEquiv_symm_apply {a : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a) (z : omegaSlit a) :
    ((biratMapEquiv ha hna).symm z : Fin 2 → ℂ) = biratMap a z.1 := by rfl

/-- `biratMapEquiv` equals its own inverse. -/
theorem biratMapEquiv_symm {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a) :
    (biratMapEquiv ha hna).symm = biratMapEquiv ha hna := by rfl

/-- Every $\sharp$-unitary matrix preserves `sParam`. -/
theorem sParam_mulVec_of_isKSharpUnitary {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsKSharpUnitary T) (a : Fin 2 → ℂ) : sParam (T *ᵥ a) = sParam a := by
  rw [sParam_def, sParam_def, hT.kInner_map]

/-- Every $\sharp$-unitary matrix maps $\Omega$ into $\Omega$. -/
theorem mulVec_mem_omegaBall_of_isKSharpUnitary {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsKSharpUnitary T) {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) : T *ᵥ a ∈ omegaBall := by
  rw [mem_omegaBall_iff, hT.kInner_map]
  exact mem_omegaBall_iff.mp ha

/-- Every $\sharp$-unitary matrix preserves nonneutrality in $\mathcal{K}$. -/
theorem not_isKNeutral_mulVec_of_isKSharpUnitary {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsKSharpUnitary T) {a : Fin 2 → ℂ} (hna : ¬ IsKNeutral a) : ¬ IsKNeutral (T *ᵥ a) := by
  rw [isKNeutral_def, hT.kInner_map]
  exact fun h ↦ hna ((isKNeutral_def a).mpr h)

/-- Equivariance of `rudinPhi` under $\sharp$-unitary matrices:
$T \widehat{\varphi}_{\mathbf{a}}(T^\sharp \mathbf{z}) =
\widehat{\varphi}_{T \mathbf{a}}(\mathbf{z})$. -/
theorem mulVec_rudinPhi_kSharp {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : IsKSharpUnitary T) (a z : Fin 2 → ℂ) :
    T *ᵥ rudinPhi a (kSharp T *ᵥ z) = rudinPhi (T *ᵥ a) z := by
  rw [rudinPhi_def, rudinPhi_def, ← kInner_mulVec_right, sParam_mulVec_of_isKSharpUnitary hT,
    Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hT.mulVec_kSharp_mulVec]

/-- Equivariance of `biratMap` under $\sharp$-unitary matrices for nonneutral
$\mathbf{a} \in \Omega$:
$T \varphi_{\mathbf{a}}(T^\sharp \mathbf{z}) = \varphi_{T \mathbf{a}}(\mathbf{z})$. -/
theorem mulVec_biratMap_kSharp {a : Fin 2 → ℂ} (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a)
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : IsKSharpUnitary T) (z : Fin 2 → ℂ) :
    T *ᵥ biratMap a (kSharp T *ᵥ z) = biratMap (T *ᵥ a) z := by
  rw [← rudinPhi_eq_biratMap ha (Or.inl hna),
    ← rudinPhi_eq_biratMap (mulVec_mem_omegaBall_of_isKSharpUnitary hT ha)
      (Or.inl (not_isKNeutral_mulVec_of_isKSharpUnitary hT hna)),
    mulVec_rudinPhi_kSharp hT]

/-- For all $z, w \in \mathbb{D}$, the squared invariant Bergman distance satisfies
$\rho(z, w)^2 = \langle \varphi_{\Phi(w)}(\Phi(z)),
\varphi_{\Phi(w)}(\Phi(z)) \rangle_{\mathcal{K}}$. -/
theorem bergmanDist_sq_eq_kInner_biratMap_phiMap {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    (bergmanDist z w : ℂ) ^ 2 =
      kInner (biratMap (phiMap w) (phiMap z)) (biratMap (phiMap w) (phiMap z)) := by
  rw [← rudinPhi_phiMap_eq_biratMap hw (phiMap z)]
  have h1 := one_sub_kInner_rudinPhi_self (phiMap_mem_omegaBall hw) (phiMap_mem_omegaSlit hz hw)
  have hre (u : ℂ) : ((1 - kInner (phiMap u) (phiMap u)).re : ℂ) =
      1 - kInner (phiMap u) (phiMap u) := by
    rw [Complex.sub_re, Complex.one_re, Complex.ofReal_sub, Complex.ofReal_one,
      ← kInner_self_eq_coe_re]
  have h2c : (((1 - kInner (phiMap z) (phiMap z)).re *
      (1 - kInner (phiMap w) (phiMap w)).re /
        ‖1 - kInner (phiMap z) (phiMap w)‖ ^ 2 : ℝ) : ℂ) = 1 - (bergmanDist z w : ℂ) ^ 2 := by
    rw [one_sub_bergmanDist_sq hz hw, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  rw [Complex.ofReal_div, Complex.ofReal_mul, hre z, hre w] at h2c
  have h3 : ((1 - kInner (phiMap w) (phiMap w)) /
      ((‖1 - kInner (phiMap z) (phiMap w)‖ ^ 2 : ℝ) : ℂ)) * (1 - kInner (phiMap z) (phiMap z)) =
      ((1 - kInner (phiMap z) (phiMap z)) * (1 - kInner (phiMap w) (phiMap w))) /
        ((‖1 - kInner (phiMap z) (phiMap w)‖ ^ 2 : ℝ) : ℂ) := by ring
  rw [h3, h2c] at h1
  linear_combination h1

/-- Real-valued form of the squared Bergman distance identity on $\mathbb{D}$:
$\rho(z, w)^2 = \mathrm{Re}\,\langle \varphi_{\Phi(w)}(\Phi(z)),
\varphi_{\Phi(w)}(\Phi(z)) \rangle_{\mathcal{K}}$. -/
theorem bergmanDist_sq_eq_re_kInner_biratMap_phiMap {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    bergmanDist z w ^ 2 =
      (kInner (biratMap (phiMap w) (phiMap z)) (biratMap (phiMap w) (phiMap z))).re := by
  have h := congrArg Complex.re (bergmanDist_sq_eq_kInner_biratMap_phiMap hz hw)
  rwa [← Complex.ofReal_pow, Complex.ofReal_re] at h

/-! ### Explicit $\sharp$-Unitary Intertwining Matrix $U_w$ (`phiIntertwineMatrix`) -/

/-- Explicit $2 \times 2$ $\sharp$-unitary involution matrix
$U_w = (2 - |w|^2)^{-1} \begin{pmatrix} 2 + |w|^2 & -2\sqrt{2}\,\overline{w} \\
2\sqrt{2}\,w & -(2 + |w|^2) \end{pmatrix}$ intertwining $\varphi_{\Phi(w)} \circ \Phi$ with the
involutive disk automorphism $z \mapsto \frac{w - z}{1 - \overline{w} z}$. -/
def phiIntertwineMatrix (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ •
    Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then ((2 + ‖w‖ ^ 2 : ℝ) : ℂ) else -2 * ((Real.sqrt 2 : ℝ) : ℂ) * conj w
      else
        if j = 0 then 2 * ((Real.sqrt 2 : ℝ) : ℂ) * w else -((2 + ‖w‖ ^ 2 : ℝ) : ℂ)

/-- Definitional expansion of `phiIntertwineMatrix`. -/
theorem phiIntertwineMatrix_def (w : ℂ) :
    phiIntertwineMatrix w =
      ((2 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ •
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then
            if j = 0 then ((2 + ‖w‖ ^ 2 : ℝ) : ℂ) else -2 * ((Real.sqrt 2 : ℝ) : ℂ) * conj w
          else
            if j = 0 then 2 * ((Real.sqrt 2 : ℝ) : ℂ) * w else -((2 + ‖w‖ ^ 2 : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem phiIntertwineMatrix_apply_zero_zero (w : ℂ) :
    phiIntertwineMatrix w 0 0 = ((2 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((2 + ‖w‖ ^ 2 : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem phiIntertwineMatrix_apply_zero_one (w : ℂ) :
    phiIntertwineMatrix w 0 1 =
      ((2 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ * (-2 * ((Real.sqrt 2 : ℝ) : ℂ) * conj w) := by rfl

@[simp, grind =]
theorem phiIntertwineMatrix_apply_one_zero (w : ℂ) :
    phiIntertwineMatrix w 1 0 =
      ((2 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ * (2 * ((Real.sqrt 2 : ℝ) : ℂ) * w) := by rfl

@[simp, grind =]
theorem phiIntertwineMatrix_apply_one_one (w : ℂ) :
    phiIntertwineMatrix w 1 1 = ((2 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹ * (-((2 + ‖w‖ ^ 2 : ℝ) : ℂ)) := by rfl

/-- `phiIntertwineMatrix w` is $\sharp$-self-adjoint ($U_w^\sharp = U_w$) for every $w \in
\mathbb{C}$. -/
@[simp]
theorem kSharp_phiIntertwineMatrix (w : ℂ) :
    kSharp (phiIntertwineMatrix w) = phiIntertwineMatrix w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, kSharp_apply_zero_zero, kSharp_apply_zero_one,
      kSharp_apply_one_zero, kSharp_apply_one_one, phiIntertwineMatrix_apply_zero_zero,
      phiIntertwineMatrix_apply_zero_one, phiIntertwineMatrix_apply_one_zero,
      phiIntertwineMatrix_apply_one_one, map_mul, map_inv₀, map_neg, map_ofNat,
      Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply] <;>
    ring

private lemma two_sub_norm_sq_complex_ne_zero {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ((2 - ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  nlinarith [norm_nonneg w]

private lemma sqrt_two_complex_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma sParam_phiMap {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    sParam (phiMap w) = 1 - ‖w‖ ^ 2 := by
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have heq := congrArg Complex.re (one_sub_kInner_phiMap_self w)
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at heq
  rw [sParam_def, heq, Real.sqrt_sq h1w]

/-- For every $w \in \mathbb{D}$, `phiIntertwineMatrix w` is an involution ($U_w^2 = I$). -/
theorem phiIntertwineMatrix_mul_self {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    phiIntertwineMatrix w * phiIntertwineMatrix w = 1 := by
  have hw_conj : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
  have hsub : ((2 - ‖w‖ ^ 2 : ℝ) : ℂ) = 2 - w * conj w := by
    rw [Complex.ofReal_sub, Complex.ofReal_ofNat, hw_conj]
  have hadd : ((2 + ‖w‖ ^ 2 : ℝ) : ℂ) = 2 + w * conj w := by
    rw [Complex.ofReal_add, Complex.ofReal_ofNat, hw_conj]
  have hden : (2 : ℂ) - w * conj w ≠ 0 := hsub ▸ two_sub_norm_sq_complex_ne_zero hw
  have hsqrt := sqrt_two_complex_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      phiIntertwineMatrix_apply_zero_zero, phiIntertwineMatrix_apply_zero_one,
      phiIntertwineMatrix_apply_one_zero, phiIntertwineMatrix_apply_one_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
      hsub, hadd]
  · rw [← one_div]; field_simp [hden]; linear_combination -4 * w * conj w * hsqrt
  · rw [← one_div]; field_simp [hden]; ring
  · rw [← one_div]; field_simp [hden]; ring
  · rw [← one_div]; field_simp [hden]; linear_combination -4 * w * conj w * hsqrt

/-- For every $w \in \mathbb{D}$, `phiIntertwineMatrix w` is $\sharp$-unitary. -/
theorem isKSharpUnitary_phiIntertwineMatrix {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    IsKSharpUnitary (phiIntertwineMatrix w) := by
  rw [isKSharpUnitary_iff, kSharp_phiIntertwineMatrix, phiIntertwineMatrix_mul_self hw]

/-- Intertwining identity on the open unit disk $\mathbb{D}$: for all $w, z \in \mathbb{D}$,
$\varphi_{\Phi(w)}(\Phi(z)) = U_w \Phi\!\left(\frac{w - z}{1 - \overline{w} z}\right)$. -/
theorem biratMap_phiMap_eq_phiIntertwineMatrix_mulVec {w z : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    biratMap (phiMap w) (phiMap z) =
      phiIntertwineMatrix w *ᵥ phiMap ((w - z) / (1 - conj w * z)) := by
  rw [← rudinPhi_phiMap_eq_biratMap hw (phiMap z), rudinPhi_def, sParam_phiMap hw]
  have hw_conj : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
  set d : ℂ := 2 - w * conj w with hd_def
  set q : ℂ := 1 - conj w * z with hq_def
  have h1m : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) = 1 - w * conj w := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, hw_conj]
  have h2m : ((2 - ‖w‖ ^ 2 : ℝ) : ℂ) = d := by
    rw [Complex.ofReal_sub, Complex.ofReal_ofNat, hw_conj, hd_def]
  have h2p : ((2 + ‖w‖ ^ 2 : ℝ) : ℂ) = 2 + w * conj w := by
    rw [Complex.ofReal_add, Complex.ofReal_ofNat, hw_conj]
  have hd : d ≠ 0 := h2m ▸ two_sub_norm_sq_complex_ne_zero hw
  have hq : q ≠ 0 := one_sub_conj_mul_ne_zero hz hw
  have h1zw_sq : 1 - kInner (phiMap z) (phiMap w) = q ^ 2 := by
    rw [one_sub_kInner_phiMap, mul_comm z (conj w), hq_def]
  have hkzw : kInner (phiMap z) (phiMap w) = 1 - q ^ 2 := by linear_combination -h1zw_sq
  have h1s : (1 : ℂ) + (1 - w * conj w) = d := by rw [hd_def]; ring
  have hsqrt := sqrt_two_complex_mul_self
  rw [h1zw_sq, hkzw, h1m, h1s]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, phiMap_apply_zero, phiMap_apply_one,
      phiIntertwineMatrix_apply_zero_zero, phiIntertwineMatrix_apply_zero_one, h2m, h2p]
    rw [← one_div (q ^ 2), ← one_div d]
    field_simp [hd, hq]
    rw [hd_def, hq_def]; ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, phiMap_apply_zero, phiMap_apply_one,
      phiIntertwineMatrix_apply_one_zero, phiIntertwineMatrix_apply_one_one, h2m, h2p]
    rw [← one_div (q ^ 2), ← one_div d]
    field_simp [hd, hq]
    rw [hd_def, hq_def]
    linear_combination -2 * w * (w - z) * (1 - conj w * z) * hsqrt

/-- For every $w \in \mathbb{D}$, `phiIntertwineMatrix w` fixes $\Phi(w)$. -/
theorem phiIntertwineMatrix_mulVec_phiMap_self {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    phiIntertwineMatrix w *ᵥ phiMap w = phiMap w := by
  have h := biratMap_phiMap_eq_phiIntertwineMatrix_mulVec hw (mem_ball_self zero_lt_one)
  rw [phiMap_zero, ← rudinPhi_phiMap_eq_biratMap hw 0, rudinPhi_apply_zero,
    sub_zero, mul_zero, sub_zero, div_one] at h
  exact h.symm

/-! ### Composition of Birational Maps and the Neutral-Vector Edge Case -/

/-- First witness vector $\mathbf{a} = (1/2, 0)^\top \in \Omega$ illustrating the neutral-vector
edge case in unguarded literal `biratMap` composition. -/
def neutralDefectVecA : Fin 2 → ℂ := ![(1 / 2 : ℂ), 0]

/-- Definitional expansion of `neutralDefectVecA`. -/
theorem neutralDefectVecA_def : neutralDefectVecA = ![(1 / 2 : ℂ), 0] := by rfl

@[simp, grind =]
theorem neutralDefectVecA_apply_zero : neutralDefectVecA 0 = 1 / 2 := by rfl

@[simp, grind =]
theorem neutralDefectVecA_apply_one : neutralDefectVecA 1 = 0 := by rfl

/-- Second witness vector $\mathbf{b} = (-1, -\sqrt{3})^\top \in \Omega_{\mathbf{a}}$ whose image
$\varphi_{\mathbf{a}}(\mathbf{b}) = (1, 1)^\top$ is a nonzero neutral vector in $\Omega$. -/
def neutralDefectVecB : Fin 2 → ℂ := ![-1, -((Real.sqrt 3 : ℝ) : ℂ)]

/-- Definitional expansion of `neutralDefectVecB`. -/
theorem neutralDefectVecB_def : neutralDefectVecB = ![-1, -((Real.sqrt 3 : ℝ) : ℂ)] := by rfl

@[simp, grind =]
theorem neutralDefectVecB_apply_zero : neutralDefectVecB 0 = -1 := by rfl

@[simp, grind =]
theorem neutralDefectVecB_apply_one : neutralDefectVecB 1 = -((Real.sqrt 3 : ℝ) : ℂ) := by rfl

private lemma sqrt_three_complex_mul_self :
    ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma kInner_neutralDefectVecB_self :
    kInner neutralDefectVecB neutralDefectVecB = (-2 : ℂ) := by
  rw [kInner_def]
  simp only [neutralDefectVecB_apply_zero, neutralDefectVecB_apply_one, map_neg, map_one,
    Complex.conj_ofReal]
  linear_combination -sqrt_three_complex_mul_self

private lemma kInner_neutralDefectVecB_neutralDefectVecA :
    kInner neutralDefectVecB neutralDefectVecA = (-1 / 2 : ℂ) := by
  rw [kInner_def]
  simp only [neutralDefectVecB_apply_zero, neutralDefectVecB_apply_one,
    neutralDefectVecA_apply_zero, neutralDefectVecA_apply_one,
    map_div₀, map_one, map_ofNat, map_zero]
  norm_num

/-- `neutralDefectVecA` belongs to $\Omega$ and is nonneutral. -/
theorem neutralDefectVecA_mem_omegaBall_and_not_isKNeutral :
    neutralDefectVecA ∈ omegaBall ∧ ¬ IsKNeutral neutralDefectVecA := by
  have hk : kInner neutralDefectVecA neutralDefectVecA = (1 / 4 : ℂ) := by
    rw [kInner_def]
    simp only [neutralDefectVecA_apply_zero, neutralDefectVecA_apply_one, map_div₀, map_one,
      map_ofNat, map_zero]
    norm_num
  exact ⟨by rw [mem_omegaBall_iff, hk]; norm_num, by rw [isKNeutral_def, hk]; norm_num⟩

/-- `neutralDefectVecB` belongs to $\Omega_{\text{neutralDefectVecA}}$ and is nonneutral. -/
theorem neutralDefectVecB_mem_omegaSlit_and_not_isKNeutral :
    neutralDefectVecB ∈ omegaSlit neutralDefectVecA ∧ ¬ IsKNeutral neutralDefectVecB := by
  have hk_bb := kInner_neutralDefectVecB_self
  have hk_ba := kInner_neutralDefectVecB_neutralDefectVecA
  exact ⟨mem_omegaSlit_iff.mpr ⟨by rw [mem_omegaBall_iff, hk_bb]; norm_num,
      by rw [hk_ba]; norm_num⟩,
    by rw [isKNeutral_def, hk_bb]; norm_num⟩

/-- Under `biratMap`, `neutralDefectVecA` maps `neutralDefectVecB` to $(1, 1)^\top$. -/
theorem biratMap_neutralDefectVecA_neutralDefectVecB :
    biratMap neutralDefectVecA neutralDefectVecB = ![1, 1] := by
  obtain ⟨ha, hna⟩ := neutralDefectVecA_mem_omegaBall_and_not_isKNeutral
  rw [← rudinPhi_eq_biratMap ha (Or.inl hna), rudinPhi_def]
  have hk_aa : (kInner neutralDefectVecA neutralDefectVecA).re = 1 / 4 := by
    rw [kInner_def]
    simp only [neutralDefectVecA_apply_zero, neutralDefectVecA_apply_one, map_div₀, map_one,
      map_ofNat, map_zero]
    norm_num
  have hs : sParam neutralDefectVecA = Real.sqrt 3 / 2 := by
    rw [sParam_def, hk_aa, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqrt3 := sqrt_three_complex_mul_self
  have h1s : (1 : ℂ) + (sParam neutralDefectVecA : ℂ) ≠ 0 :=
    one_add_sParam_ne_zero neutralDefectVecA
  rw [kInner_neutralDefectVecB_neutralDefectVecA, hs, Complex.ofReal_div, Complex.ofReal_ofNat] at *
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      neutralDefectVecA_apply_zero, neutralDefectVecB_apply_zero, Matrix.cons_val_zero]
    field_simp [h1s]; linear_combination hsqrt3
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      neutralDefectVecA_apply_one, neutralDefectVecB_apply_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    field_simp [h1s]; linear_combination (2 + ((Real.sqrt 3 : ℝ) : ℂ)) * hsqrt3

/-- The image `biratMap neutralDefectVecA neutralDefectVecB` is neutral in $\mathcal{K}$. -/
theorem isKNeutral_biratMap_neutralDefectVecA_neutralDefectVecB :
    IsKNeutral (biratMap neutralDefectVecA neutralDefectVecB) := by
  rw [biratMap_neutralDefectVecA_neutralDefectVecB, isKNeutral_def, kInner_def]; simp

/-- The image `biratMap neutralDefectVecA neutralDefectVecB` is nonzero. -/
theorem biratMap_neutralDefectVecA_neutralDefectVecB_ne_zero :
    biratMap neutralDefectVecA neutralDefectVecB ≠ 0 := by
  rw [biratMap_neutralDefectVecA_neutralDefectVecB]
  intro h; have h0 := congrFun h 0; simp at h0

/-- Refutation of the unguarded literal `biratMap` composition claim: although
`neutralDefectVecA ∈ omegaBall` and `neutralDefectVecB ∈ omegaSlit neutralDefectVecA` are both
nonneutral, no $\sharp$-unitary matrix $T$ satisfies
$\varphi_{\mathbf{b}}(\varphi_{\mathbf{a}}(\mathbf{z})) =
T \varphi_{\varphi_{\mathbf{a}}(\mathbf{b})}(\mathbf{z})$ across
$\Omega_{\mathbf{a}} \cap \Omega_{\varphi_{\mathbf{a}}(\mathbf{b})}$. -/
theorem not_exists_isKSharpUnitary_biratMap_comp_neutralDefect :
    ¬ ∃ T : Matrix (Fin 2) (Fin 2) ℂ,
      IsKSharpUnitary T ∧
        ∀ z ∈ omegaSlit neutralDefectVecA ∩
            omegaSlit (biratMap neutralDefectVecA neutralDefectVecB),
          biratMap neutralDefectVecB (biratMap neutralDefectVecA z) =
            T *ᵥ biratMap (biratMap neutralDefectVecA neutralDefectVecB) z := by
  rintro ⟨T, hT, hcomp⟩
  obtain ⟨ha, hna⟩ := neutralDefectVecA_mem_omegaBall_and_not_isKNeutral
  obtain ⟨hb, hnb⟩ := neutralDefectVecB_mem_omegaSlit_and_not_isKNeutral
  have hc_eq := biratMap_neutralDefectVecA_neutralDefectVecB
  have hk_ac : kInner neutralDefectVecA (![(1 : ℂ), 1] : Fin 2 → ℂ) = 1 / 2 := by
    rw [kInner_def]
    simp only [neutralDefectVecA_apply_zero, neutralDefectVecA_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one]; norm_num
  have hz_mem : neutralDefectVecA ∈ omegaSlit neutralDefectVecA ∩
      omegaSlit (biratMap neutralDefectVecA neutralDefectVecB) := by
    rw [hc_eq]
    exact ⟨self_mem_omegaSlit ha, mem_omegaSlit_iff.mpr ⟨ha, by rw [hk_ac]; norm_num⟩⟩
  have heval := hcomp neutralDefectVecA hz_mem
  rw [biratMap_apply_self ha hna,
    biratMap_apply_zero (mem_omegaSlit_iff.mp hb).1 hnb, hc_eq] at heval
  have hc_ne : (![(1 : ℂ), 1] : Fin 2 → ℂ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  have hc_neut : IsKNeutral (![(1 : ℂ), 1] : Fin 2 → ℂ) := by
    rw [isKNeutral_def, kInner_def]; simp
  have hs_c : sParam (![(1 : ℂ), 1] : Fin 2 → ℂ) = 1 := by
    rw [sParam_def, (isKNeutral_iff_re _).mp hc_neut, sub_zero, Real.sqrt_one]
  have hbirat_ca : biratMap (![(1 : ℂ), 1] : Fin 2 → ℂ) neutralDefectVecA = ![1, 2] := by
    rw [biratMap_of_ne_zero hc_ne, biratCompProj_def, biratProj_apply_of_neutral hc_neut,
      hs_c, hk_ac]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
        smul_eq_mul, neutralDefectVecA_apply_zero, Matrix.cons_val_zero]; norm_num
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
        smul_eq_mul, neutralDefectVecA_apply_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      norm_num
  rw [hbirat_ca] at heval
  have hk_eq : kInner neutralDefectVecB neutralDefectVecB =
      kInner (![(1 : ℂ), 2] : Fin 2 → ℂ) (![(1 : ℂ), 2] : Fin 2 → ℂ) := by
    rw [heval, hT.kInner_map]
  have hk_12 : kInner (![(1 : ℂ), 2] : Fin 2 → ℂ) (![(1 : ℂ), 2] : Fin 2 → ℂ) = (-3 : ℂ) := by
    rw [kInner_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_ofNat]; norm_num
  rw [kInner_neutralDefectVecB_self, hk_12] at hk_eq
  norm_num at hk_eq

private def kInnerLeftLin (d : Fin 2 → ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun z := kInner z d
  map_add' u v := kInner_add_left u v d
  map_smul' r u := kInner_smul_left r u d

@[simp]
private lemma kInnerLeftLin_apply (d z : Fin 2 → ℂ) : kInnerLeftLin d z = kInner z d := by rfl

private def rudinLin (d : Fin 2 → ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun w := (kInner w d / (1 + (sParam d : ℂ))) • d + (sParam d : ℂ) • w
  map_add' u v := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kInner_add_left]; ring
  map_smul' r u := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, kInner_smul_left]; ring

private lemma rudinPhi_eq_inv_smul_sub_rudinLin (d w : Fin 2 → ℂ) :
    rudinPhi d w = (1 - kInner w d)⁻¹ • (d - rudinLin d w) := by
  rw [rudinPhi_def, rudinLin, LinearMap.coe_mk, AddHom.coe_mk, sub_add_eq_sub_sub]

private lemma continuousOn_rudinPhi (d : Fin 2 → ℂ) :
    ContinuousOn (rudinPhi d) (omegaSlit d) := by
  change ContinuousOn (fun z ↦ rudinPhi d z) (omegaSlit d)
  simp_rw [rudinPhi_def, kInner_def]
  have hcont_den : Continuous fun z : Fin 2 → ℂ ↦ 1 - (z 0 * conj (d 0) - z 1 * conj (d 1)) := by
    fun_prop
  have hcont_num : Continuous fun z : Fin 2 → ℂ ↦
      d - ((z 0 * conj (d 0) - z 1 * conj (d 1)) / (1 + (sParam d : ℂ))) • d -
        (sParam d : ℂ) • z := by
    fun_prop
  exact (hcont_den.continuousOn.inv₀ fun z hz ↦ by
    rw [← kInner_def]
    exact sub_ne_zero.mpr (mem_omegaSlit_iff.mp hz).2.symm).smul hcont_num.continuousOn

private def matrixOfLinearMap (L : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ L (Pi.single j 1) i

private lemma matrixOfLinearMap_mulVec (L : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (u : Fin 2 → ℂ) :
    matrixOfLinearMap L *ᵥ u = L u := by
  have hu : u = u 0 • Pi.single 0 (1 : ℂ) + u 1 • Pi.single 1 (1 : ℂ) := by
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne,
        mul_zero, add_zero]
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, ne_eq, one_ne_zero,
        not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_zero, Pi.single_eq_same,
        mul_one, zero_add]
  conv_rhs => rw [hu, map_add, map_smul, map_smul]
  ext i
  simp only [matrixOfLinearMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma rudinPhi_triple_denom {a b u : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hb : b ∈ omegaSlit a)
    (huc : kInner u (rudinPhi a b) ≠ 1) (h_cu_a : kInner (rudinPhi (rudinPhi a b) u) a ≠ 1) :
    (1 - kInner u (rudinPhi a b)) * (1 - kInner (rudinPhi (rudinPhi a b) u) a) *
      (1 - kInner (rudinPhi a (rudinPhi (rudinPhi a b) u)) b) =
      (1 - kInner a b) * (1 - kInner (rudinPhi a b) (rudinPhi a b)) := by
  set c := rudinPhi a b
  have hc : c ∈ omegaBall := (mem_omegaSlit_iff.mp (rudinPhi_mem_omegaSlit ha hb)).1
  have h1uc : 1 - kInner u c ≠ 0 := sub_ne_zero.mpr huc.symm
  have h1_cu_a : 1 - kInner (rudinPhi c u) a ≠ 0 := sub_ne_zero.mpr h_cu_a.symm
  rw [one_sub_kInner_rudinPhi_left_of_ne_one ha h_cu_a (mem_omegaSlit_iff.mp hb).2,
    show rudinPhi a b = c from rfl, one_sub_kInner_rudinPhi_self_right hc huc]
  field_simp [h1uc, h1_cu_a]

private lemma exists_matrix_rudinPhi_triple_eq_mulVec {a b : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hb : b ∈ omegaSlit a) :
    ∃ T : Matrix (Fin 2) (Fin 2) ℂ, ∀ u : Fin 2 → ℂ,
      kInner u (rudinPhi a b) ≠ 1 → kInner (rudinPhi (rudinPhi a b) u) a ≠ 1 →
      rudinPhi b (rudinPhi a (rudinPhi (rudinPhi a b) u)) = T *ᵥ u := by
  set c := rudinPhi a b
  obtain ⟨hb_ball, hba⟩ := mem_omegaSlit_iff.mp hb
  obtain ⟨hc, hca⟩ := mem_omegaSlit_iff.mp (rudinPhi_mem_omegaSlit ha hb)
  have hac : rudinPhi a c = b := rudinPhi_rudinPhi ha hba
  set D : ℂ := (1 - kInner a b) * (1 - kInner c c)
  have hD : D ≠ 0 := mul_ne_zero (one_sub_kInner_right_ne_zero hba) (one_sub_kInner_self_ne_zero hc)
  let α₀ : ℂ := 1 - kInner c a
  let α₁ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := (kInnerLeftLin a).comp (rudinLin c) - kInnerLeftLin c
  let v₁ : Fin 2 → ℂ := a - rudinLin a c
  let L₁ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    (rudinLin a).comp (rudinLin c) - (kInnerLeftLin c).smulRight a
  let v₂ : Fin 2 → ℂ := α₀ • b - rudinLin b v₁
  let L₂ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := α₁.smulRight b - (rudinLin b).comp L₁
  let T : Matrix (Fin 2) (Fin 2) ℂ := matrixOfLinearMap (D⁻¹ • L₂)
  have htriple_aff : ∀ u : Fin 2 → ℂ, kInner u c ≠ 1 → kInner (rudinPhi c u) a ≠ 1 →
      rudinPhi b (rudinPhi a (rudinPhi c u)) = D⁻¹ • v₂ + T *ᵥ u := by
    intro u huc h_cu_a
    set q := 1 - kInner u c
    set w₁ := rudinPhi c u
    set q₁ := 1 - kInner w₁ a
    set w₂ := rudinPhi a w₁
    set q₂ := 1 - kInner w₂ b
    have hq : q ≠ 0 := sub_ne_zero.mpr huc.symm
    have hq₁ : q₁ ≠ 0 := sub_ne_zero.mpr h_cu_a.symm
    have hqq₁q₂ : q * q₁ * q₂ = D := rudinPhi_triple_denom ha hb huc h_cu_a
    have hq₂ : q₂ ≠ 0 := fun h0 ↦ hD (by rw [← hqq₁q₂, h0, mul_zero])
    have hqw₁ : q • w₁ = c - rudinLin c u := by
      rw [show w₁ = rudinPhi c u from rfl, rudinPhi_eq_inv_smul_sub_rudinLin, smul_inv_smul₀ hq]
    have hqq₁ : q * q₁ = α₀ + α₁ u := by
      calc
        q * (1 - kInner w₁ a) = q - kInner (q • w₁) a := by rw [kInner_smul_left]; ring
        _ = (1 - kInner u c) - kInner (c - rudinLin c u) a := by rw [hqw₁]
        _ = α₀ + α₁ u := by
            simp only [α₀, α₁, LinearMap.sub_apply, LinearMap.comp_apply,
              kInnerLeftLin_apply, kInner_sub_left]; ring
    have hqq₁w₂ : (q * q₁) • w₂ = v₁ + L₁ u := by
      calc
        (q * q₁) • w₂ = q • (q₁ • rudinPhi a w₁) := mul_smul q q₁ w₂
        _ = q • (a - rudinLin a w₁) := by
            rw [rudinPhi_eq_inv_smul_sub_rudinLin, smul_inv_smul₀ hq₁]
        _ = (1 - kInner u c) • a - rudinLin a (c - rudinLin c u) := by
            rw [smul_sub, ← LinearMap.map_smul, hqw₁]
        _ = v₁ + L₁ u := by
            simp only [v₁, L₁, map_sub, LinearMap.sub_apply, LinearMap.comp_apply,
              LinearMap.smulRight_apply, kInnerLeftLin_apply]
            ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hDw₃ : D • rudinPhi b w₂ = v₂ + L₂ u := by
      calc
        D • rudinPhi b w₂ = (q * q₁) • (q₂ • rudinPhi b w₂) := by
            rw [← hqq₁q₂, mul_smul (q * q₁) q₂]
        _ = (q * q₁) • (b - rudinLin b w₂) := by
            rw [rudinPhi_eq_inv_smul_sub_rudinLin, smul_inv_smul₀ hq₂]
        _ = (α₀ + α₁ u) • b - rudinLin b (v₁ + L₁ u) := by
            rw [smul_sub, ← LinearMap.map_smul, hqq₁w₂, hqq₁]
        _ = v₂ + L₂ u := by
            simp only [v₂, L₂, map_add, LinearMap.sub_apply, LinearMap.comp_apply,
              LinearMap.smulRight_apply]
            ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [matrixOfLinearMap_mulVec]
    calc
      rudinPhi b w₂ = D⁻¹ • (D • rudinPhi b w₂) := (inv_smul_smul₀ hD _).symm
      _ = D⁻¹ • v₂ + (D⁻¹ • L₂) u := by rw [hDw₃, smul_add]; rfl
  have hv₂_zero : D⁻¹ • v₂ = 0 := by
    have h0 := htriple_aff 0 (by simp) (by simpa only [rudinPhi_apply_zero] using hca)
    rw [Matrix.mulVec_zero, add_zero, rudinPhi_apply_zero, hac, rudinPhi_apply_self hb_ball] at h0
    exact h0.symm
  exact ⟨T, fun u huc h_cu_a ↦ by rw [htriple_aff u huc h_cu_a, hv₂_zero, zero_add]⟩

private lemma isKSharpUnitary_of_kInner_eq_on_ball {T : Matrix (Fin 2) (Fin 2) ℂ}
    {ε : ℝ} (hε : 0 < ε)
    (hball : ∀ u ∈ Metric.ball (0 : Fin 2 → ℂ) ε, kInner (T *ᵥ u) (T *ᵥ u) = kInner u u) :
    IsKSharpUnitary T := by
  rw [isKSharpUnitary_iff_kInner_self]
  intro z
  set r : ℝ := ε / (2 * (‖z‖ + 1))
  have hden_pos : 0 < 2 * (‖z‖ + 1) := by linarith [norm_nonneg z]
  have hr_pos : 0 < r := div_pos hε hden_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hu_mem : ((r : ℂ) • z) ∈ Metric.ball (0 : Fin 2 → ℂ) ε := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg hr_pos.le]
    have hlt : ε / (2 * (‖z‖ + 1)) * ‖z‖ ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos zero_lt_two]
      nlinarith [norm_nonneg z]
    linarith
  have hu_eq := hball ((r : ℂ) • z) hu_mem
  simp only [Matrix.mulVec_smul, kInner_smul_left, kInner_smul_right,
    Complex.conj_ofReal] at hu_eq
  exact mul_left_cancel₀ hr_ne (mul_left_cancel₀ hr_ne (by linear_combination hu_eq))

/-- Unconditional composition law for `rudinPhi`: for every $\mathbf{a} \in \Omega$ and
$\mathbf{b} \in \Omega_{\mathbf{a}}$, there exists a $\sharp$-unitary matrix $T$ such that
$\widehat{\varphi}_{\mathbf{b}}(\widehat{\varphi}_{\mathbf{a}}(\mathbf{z})) =
T \widehat{\varphi}_{\widehat{\varphi}_{\mathbf{a}}(\mathbf{b})}(\mathbf{z})$ for all
$\mathbf{z} \in \Omega_{\mathbf{a}} \cap \Omega_{\widehat{\varphi}_{\mathbf{a}}(\mathbf{b})}$. -/
theorem exists_isKSharpUnitary_rudinPhi_comp {a b : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hb : b ∈ omegaSlit a) :
    ∃ T : Matrix (Fin 2) (Fin 2) ℂ,
      IsKSharpUnitary T ∧
        ∀ z ∈ omegaSlit a ∩ omegaSlit (rudinPhi a b),
          rudinPhi b (rudinPhi a z) = T *ᵥ rudinPhi (rudinPhi a b) z := by
  obtain ⟨T, htriple⟩ := exists_matrix_rudinPhi_triple_eq_mulVec ha hb
  set c := rudinPhi a b
  obtain ⟨hb_ball, hba⟩ := mem_omegaSlit_iff.mp hb
  have hc_slit : c ∈ omegaSlit a := rudinPhi_mem_omegaSlit ha hb
  obtain ⟨hc, _⟩ := mem_omegaSlit_iff.mp hc_slit
  have h1ab : 1 - kInner a b ≠ 0 := one_sub_kInner_right_ne_zero hba
  have hD : (1 - kInner a b) * (1 - kInner c c) ≠ 0 :=
    mul_ne_zero h1ab (one_sub_kInner_self_ne_zero hc)
  refine ⟨T, ?_, fun z ⟨hz_a, hz_c⟩ ↦ ?_⟩
  · let U : Set (Fin 2 → ℂ) := omegaSlit c ∩ rudinPhi c ⁻¹' omegaSlit a
    have hU_open : IsOpen U :=
      (continuousOn_rudinPhi c).isOpen_inter_preimage (isOpen_omegaSlit c) (isOpen_omegaSlit a)
    have h0U : (0 : Fin 2 → ℂ) ∈ U :=
      ⟨zero_mem_omegaSlit c, by simpa only [mem_preimage, rudinPhi_apply_zero] using hc_slit⟩
    obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
    refine isKSharpUnitary_of_kInner_eq_on_ball hε_pos fun u hu_ball ↦ ?_
    obtain ⟨hu_c, hw₁_a⟩ := hball_sub hu_ball
    have huc : kInner u c ≠ 1 := (mem_omegaSlit_iff.mp hu_c).2
    have h_cu_a : kInner (rudinPhi c u) a ≠ 1 := (mem_omegaSlit_iff.mp hw₁_a).2
    have hdenom_eq := rudinPhi_triple_denom ha hb huc h_cu_a
    have hw₂_b : rudinPhi a (rudinPhi c u) ∈ omegaSlit b := by
      refine mem_omegaSlit_iff.mpr ⟨(mem_omegaSlit_iff.mp (rudinPhi_mem_omegaSlit ha hw₁_a)).1,
        fun h1 ↦ hD ?_⟩
      rw [← hdenom_eq, h1, sub_self, mul_zero]
    have h_n1 := ofReal_norm_sq_one_sub_ne_zero (sub_ne_zero.mpr huc.symm)
    have h_n2 := ofReal_norm_sq_one_sub_ne_zero (sub_ne_zero.mpr h_cu_a.symm)
    have h_n3 := ofReal_norm_sq_one_sub_ne_zero
      (sub_ne_zero.mpr (mem_omegaSlit_iff.mp hw₂_b).2.symm)
    have h_nab := ofReal_norm_sq_one_sub_ne_zero h1ab
    have hnorm_prod :
        ((‖1 - kInner u c‖ ^ 2 : ℝ) : ℂ) * ((‖1 - kInner (rudinPhi c u) a‖ ^ 2 : ℝ) : ℂ) *
            ((‖1 - kInner (rudinPhi a (rudinPhi c u)) b‖ ^ 2 : ℝ) : ℂ) =
          ((‖1 - kInner a b‖ ^ 2 : ℝ) : ℂ) * ((‖1 - kInner c c‖ ^ 2 : ℝ) : ℂ) := by
      have hn := congrArg (fun x : ℂ ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)) hdenom_eq
      simpa only [norm_mul, mul_pow, Complex.ofReal_mul] using hn
    have hcc_nn : 0 ≤ 1 - (kInner c c).re := sub_nonneg.mpr (mem_omegaBall_iff.mp hc).le
    have hnorm_cc : ((‖1 - kInner c c‖ ^ 2 : ℝ) : ℂ) = (1 - kInner c c) ^ 2 := by
      have hc_eq : 1 - kInner c c = ((1 - (kInner c c).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, ← kInner_self_eq_coe_re]
      rw [hc_eq, Complex.norm_of_nonneg hcc_nn, ← Complex.ofReal_pow]
    have hnorm_ba : ‖1 - kInner b a‖ = ‖1 - kInner a b‖ := by
      rw [← one_sub_kInner_conj b a, Complex.norm_conj]
    have hc_self := one_sub_kInner_rudinPhi_self ha hb
    rw [show rudinPhi a b = c from rfl, hnorm_ba] at hc_self
    have hc_prod : ((‖1 - kInner a b‖ ^ 2 : ℝ) : ℂ) * (1 - kInner c c) =
        (1 - kInner a a) * (1 - kInner b b) := by rw [hc_self]; field_simp [h_nab]
    have hden_val :
        ((‖1 - kInner u c‖ ^ 2 : ℝ) : ℂ) * ((‖1 - kInner (rudinPhi c u) a‖ ^ 2 : ℝ) : ℂ) *
            ((‖1 - kInner (rudinPhi a (rudinPhi c u)) b‖ ^ 2 : ℝ) : ℂ) =
          (1 - kInner a a) * (1 - kInner b b) * (1 - kInner c c) := by
      rw [hnorm_prod, hnorm_cc]
      linear_combination (1 - kInner c c) * hc_prod
    have h1_Tu : 1 - kInner (T *ᵥ u) (T *ᵥ u) = 1 - kInner u u := by
      rw [← htriple u huc h_cu_a, one_sub_kInner_rudinPhi_self hb_ball hw₂_b,
        one_sub_kInner_rudinPhi_self ha hw₁_a, one_sub_kInner_rudinPhi_self hc hu_c]
      field_simp [h_n1, h_n2, h_n3]
      linear_combination -(1 - kInner u u) * hden_val
    linear_combination -h1_Tu
  · have hzc : kInner z c ≠ 1 := (mem_omegaSlit_iff.mp hz_c).2
    have huc : kInner (rudinPhi c z) c ≠ 1 :=
      (mem_omegaSlit_iff.mp (rudinPhi_mem_omegaSlit hc hz_c)).2
    have h_cu_z : rudinPhi c (rudinPhi c z) = z := rudinPhi_rudinPhi hc hzc
    have h_cu_a : kInner (rudinPhi c (rudinPhi c z)) a ≠ 1 :=
      h_cu_z.symm ▸ (mem_omegaSlit_iff.mp hz_a).2
    have h := htriple (rudinPhi c z) huc h_cu_a
    rwa [h_cu_z] at h

/-- Sharp repaired composition law for literal `biratMap`: when $\mathbf{a} \in \Omega$ and
$\mathbf{b} \in \Omega_{\mathbf{a}}$ are nonneutral and $\varphi_{\mathbf{a}}(\mathbf{b})$ is
either nonneutral or $\mathbf{0}$, there exists a $\sharp$-unitary matrix $T$ such that
$\varphi_{\mathbf{b}}(\varphi_{\mathbf{a}}(\mathbf{z})) =
T \varphi_{\varphi_{\mathbf{a}}(\mathbf{b})}(\mathbf{z})$ on
$\Omega_{\mathbf{a}} \cap \Omega_{\varphi_{\mathbf{a}}(\mathbf{b})}$. -/
theorem exists_isKSharpUnitary_biratMap_comp {a b : Fin 2 → ℂ}
    (ha : a ∈ omegaBall) (hna : ¬ IsKNeutral a)
    (hb : b ∈ omegaSlit a) (hnb : ¬ IsKNeutral b)
    (hnc : ¬ IsKNeutral (biratMap a b) ∨ biratMap a b = 0) :
    ∃ T : Matrix (Fin 2) (Fin 2) ℂ,
      IsKSharpUnitary T ∧
        ∀ z ∈ omegaSlit a ∩ omegaSlit (biratMap a b),
          biratMap b (biratMap a z) = T *ᵥ biratMap (biratMap a b) z := by
  obtain ⟨T, hT, hcomp⟩ := exists_isKSharpUnitary_rudinPhi_comp ha hb
  have hab_eq : rudinPhi a b = biratMap a b := rudinPhi_eq_biratMap ha (Or.inl hna) b
  have hc_ball : biratMap a b ∈ omegaBall :=
    hab_eq ▸ (mem_omegaSlit_iff.mp (rudinPhi_mem_omegaSlit ha hb)).1
  refine ⟨T, hT, fun z hz ↦ ?_⟩
  rw [← hab_eq] at hz
  have h := hcomp z hz
  rwa [hab_eq, rudinPhi_eq_biratMap ha (Or.inl hna) z,
    rudinPhi_eq_biratMap (mem_omegaSlit_iff.mp hb).1 (Or.inl hnb) (biratMap a z),
    rudinPhi_eq_biratMap hc_ball hnc z] at h

end Papers.arxiv_2508_17698

end
