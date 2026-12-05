module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2504_09661.KaufmanSpinorSectors

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Kaufman's Spinor Analysis: Block-Circulant Matrices, Hyperbolic Triangle, and Eigenvectors

Formalization of the block-circulant matrix analysis, momentum block $M_k$, hyperbolic triangle
relations, and explicit Bloch eigenvectors of Subsection 6.4 (`chapter:6.5`, lines 4347–4536) of
"Ising 100: review of solutions" (`arXiv:2504.09661v1`):

1. **$2n \times 2n$ rotation matrices and spinor lifts**: `kaufmanRot2`, `kaufmanDiagRot`,
   `kaufmanRbRot`, `kaufmanRaRot`, `kaufmanV0Rot`, and the spinor-lift theorems
   `isKaufmanSpinLift_kaufmanDiagSpin`, `isKaufmanSpinLift_kaufmanVaSector`, and
   `isKaufmanSpinLift_kaufmanV0Spin`.
2. **Block-circulant decomposition**: $2 \times 2$ blocks `kaufmanBlockA` and `kaufmanBlockB` and
   the uniform block-entry formula `kaufmanV0Rot_block` valid for all $n \ge 1$.
3. **Momentum block $M_k$, hyperbolic triangle, and eigenvectors**: `kaufmanMk`,
   `det_kaufmanMk` ($\det M_k = 1$), `trace_kaufmanMk`, `kaufmanGammaAngle`, `kaufmanDelta`,
   `kaufmanMk_eq_hyperbolic`, `kaufmanUkUp`/`kaufmanUkDown`, and `kaufmanPhiUp`/`kaufmanPhiDown`.

## Source correspondence
- Section 6 (`chapter:6.5`), lines 4347–4536 of `arXiv:2504.09661v1`.
-/

public section

namespace Papers.arxiv_2504_09661

open Complex Matrix QuantumInformation ProbabilityTheory

/-! ### 1. Disjoint Plane-Rotation Products & Spinor Lifts (L4347–4381) -/

private noncomputable def planeRotList {n : ℕ}
    (l : List (Fin (2 * n) × Fin (2 * n) × ℂ)) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (l.map fun t ↦ kaufmanPlaneRot n t.1 t.2.1 t.2.2).prod

private noncomputable def planeRotListInv {n : ℕ}
    (l : List (Fin (2 * n) × Fin (2 * n) × ℂ)) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (l.reverse.map fun t ↦ kaufmanPlaneRot n t.1 t.2.1 (-t.2.2)).prod

private lemma planeRotList_mul_inv {n : ℕ} :
    ∀ l : List (Fin (2 * n) × Fin (2 * n) × ℂ), (∀ t ∈ l, t.1 ≠ t.2.1) →
      planeRotList l * planeRotListInv l = 1
  | [], _ => by simp [planeRotList, planeRotListInv]
  | t :: tl, h => by
    have ht : t.1 ≠ t.2.1 := h t List.mem_cons_self
    have htl := planeRotList_mul_inv tl fun u hu ↦ h u (List.mem_cons_of_mem t hu)
    simp only [planeRotList, planeRotListInv, List.map_cons, List.prod_cons, List.reverse_cons,
      List.map_append, List.prod_append]
    calc kaufmanPlaneRot n t.1 t.2.1 t.2.2 * planeRotList tl *
          (planeRotListInv tl * kaufmanPlaneRot n t.1 t.2.1 (-t.2.2)) =
        kaufmanPlaneRot n t.1 t.2.1 t.2.2 * (planeRotList tl * planeRotListInv tl) *
          kaufmanPlaneRot n t.1 t.2.1 (-t.2.2) := by simp [mul_assoc]
      _ = 1 := by rw [htl, mul_one, kaufmanPlaneRot_mul_neg ht]

private lemma planeRotList_inv_mul {n : ℕ} :
    ∀ l : List (Fin (2 * n) × Fin (2 * n) × ℂ), (∀ t ∈ l, t.1 ≠ t.2.1) →
      planeRotListInv l * planeRotList l = 1
  | [], _ => by simp [planeRotList, planeRotListInv]
  | t :: tl, h => by
    have ht : t.1 ≠ t.2.1 := h t List.mem_cons_self
    have htl := planeRotList_inv_mul tl fun u hu ↦ h u (List.mem_cons_of_mem t hu)
    simp only [planeRotList, planeRotListInv, List.map_cons, List.prod_cons, List.reverse_cons,
      List.map_append, List.prod_append]
    calc planeRotListInv tl * kaufmanPlaneRot n t.1 t.2.1 (-t.2.2) *
          (kaufmanPlaneRot n t.1 t.2.1 t.2.2 * planeRotList tl) =
        planeRotListInv tl *
          (kaufmanPlaneRot n t.1 t.2.1 (-t.2.2) * kaufmanPlaneRot n t.1 t.2.1 t.2.2) *
          planeRotList tl := by simp [mul_assoc]
      _ = 1 := by
        have hneg :
            kaufmanPlaneRot n t.1 t.2.1 (-t.2.2) * kaufmanPlaneRot n t.1 t.2.1 t.2.2 = 1 := by
          simpa using kaufmanPlaneRot_mul_neg ht (-t.2.2)
        rw [hneg, mul_one, htl]

private lemma planeRotList_conj_disjoint {n : ℕ} (i : Fin (2 * n)) :
    ∀ l : List (Fin (2 * n) × Fin (2 * n) × ℂ),
      (∀ t ∈ l, t.1 ≠ t.2.1) → (∀ t ∈ l, i ≠ t.1 ∧ i ≠ t.2.1) →
      planeRotListInv l * kaufmanGamma n i * planeRotList l = kaufmanGamma n i
  | [], _, _ => by simp [planeRotList, planeRotListInv]
  | t :: tl, hne, hdis => by
    have ht : t.1 ≠ t.2.1 := hne t List.mem_cons_self
    have hdi := hdis t List.mem_cons_self
    have hconj : kaufmanPlaneRot n t.1 t.2.1 (-t.2.2) * kaufmanGamma n i *
        kaufmanPlaneRot n t.1 t.2.1 t.2.2 = kaufmanGamma n i := by
      simpa using kaufmanPlaneRot_conj_other ht hdi.1 hdi.2 (-t.2.2)
    have htl := planeRotList_conj_disjoint i tl
      (fun u hu ↦ hne u (List.mem_cons_of_mem t hu))
      (fun u hu ↦ hdis u (List.mem_cons_of_mem t hu))
    simp only [planeRotList, planeRotListInv, List.map_cons, List.prod_cons, List.reverse_cons,
      List.map_append, List.prod_append]
    calc planeRotListInv tl * kaufmanPlaneRot n t.1 t.2.1 (-t.2.2) * kaufmanGamma n i *
          (kaufmanPlaneRot n t.1 t.2.1 t.2.2 * planeRotList tl) =
        planeRotListInv tl *
          (kaufmanPlaneRot n t.1 t.2.1 (-t.2.2) * kaufmanGamma n i *
            kaufmanPlaneRot n t.1 t.2.1 t.2.2) * planeRotList tl := by simp [mul_assoc]
      _ = kaufmanGamma n i := by rw [hconj, htl]

private lemma planeRotList_conj_mem {n : ℕ} :
    ∀ (l : List (Fin (2 * n) × Fin (2 * n) × ℂ)),
      (∀ t ∈ l, t.1 ≠ t.2.1) →
      l.Pairwise (fun t u ↦ t.1 ≠ u.1 ∧ t.1 ≠ u.2.1 ∧ t.2.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1) →
      ∀ t ∈ l,
        planeRotListInv l * kaufmanGamma n t.1 * planeRotList l =
          Complex.cos t.2.2 • kaufmanGamma n t.1 + Complex.sin t.2.2 • kaufmanGamma n t.2.1 ∧
        planeRotListInv l * kaufmanGamma n t.2.1 * planeRotList l =
          (-Complex.sin t.2.2) • kaufmanGamma n t.1 + Complex.cos t.2.2 • kaufmanGamma n t.2.1
  | [], _, _, _, h => nomatch h
  | hd :: tl, hne, hpw, t, ht => by
    rw [List.pairwise_cons] at hpw
    have hhd : hd.1 ≠ hd.2.1 := hne hd List.mem_cons_self
    have hne_tl : ∀ u ∈ tl, u.1 ≠ u.2.1 := fun u hu ↦ hne u (List.mem_cons_of_mem hd hu)
    rcases List.mem_cons.mp ht with rfl | htl
    · have hfix1 := planeRotList_conj_disjoint t.1 tl hne_tl fun u hu ↦
        ⟨(hpw.1 u hu).1, (hpw.1 u hu).2.1⟩
      have hfix2 := planeRotList_conj_disjoint t.2.1 tl hne_tl fun u hu ↦
        ⟨(hpw.1 u hu).2.2.1, (hpw.1 u hu).2.2.2⟩
      have hc1 : kaufmanPlaneRot n t.1 t.2.1 (-t.2.2) * kaufmanGamma n t.1 *
          kaufmanPlaneRot n t.1 t.2.1 t.2.2 =
          Complex.cos t.2.2 • kaufmanGamma n t.1 + Complex.sin t.2.2 • kaufmanGamma n t.2.1 := by
        have h := kaufmanPlaneRot_conj_first hhd (-t.2.2)
        rw [neg_neg, Complex.cos_neg, Complex.sin_neg, neg_smul, sub_neg_eq_add] at h
        exact h
      have hc2 : kaufmanPlaneRot n t.1 t.2.1 (-t.2.2) * kaufmanGamma n t.2.1 *
          kaufmanPlaneRot n t.1 t.2.1 t.2.2 =
          (-Complex.sin t.2.2) • kaufmanGamma n t.1 + Complex.cos t.2.2 • kaufmanGamma n t.2.1 := by
        have h := kaufmanPlaneRot_conj_second hhd (-t.2.2)
        rw [neg_neg, Complex.cos_neg, Complex.sin_neg] at h
        exact h
      simp only [planeRotList, planeRotListInv, List.map_cons, List.prod_cons, List.reverse_cons,
        List.map_append, List.prod_append]
      constructor
      · calc planeRotListInv tl * kaufmanPlaneRot n t.1 t.2.1 (-t.2.2) * kaufmanGamma n t.1 *
              (kaufmanPlaneRot n t.1 t.2.1 t.2.2 * planeRotList tl) =
            planeRotListInv tl *
              (kaufmanPlaneRot n t.1 t.2.1 (-t.2.2) * kaufmanGamma n t.1 *
                kaufmanPlaneRot n t.1 t.2.1 t.2.2) * planeRotList tl := by simp [mul_assoc]
          _ = planeRotListInv tl *
              (Complex.cos t.2.2 • kaufmanGamma n t.1 +
                Complex.sin t.2.2 • kaufmanGamma n t.2.1) * planeRotList tl := by rw [hc1]
          _ = Complex.cos t.2.2 • (planeRotListInv tl * kaufmanGamma n t.1 * planeRotList tl) +
              Complex.sin t.2.2 •
                (planeRotListInv tl * kaufmanGamma n t.2.1 * planeRotList tl) := by
              rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
          _ = _ := by rw [hfix1, hfix2]
      · calc planeRotListInv tl * kaufmanPlaneRot n t.1 t.2.1 (-t.2.2) * kaufmanGamma n t.2.1 *
              (kaufmanPlaneRot n t.1 t.2.1 t.2.2 * planeRotList tl) =
            planeRotListInv tl *
              (kaufmanPlaneRot n t.1 t.2.1 (-t.2.2) * kaufmanGamma n t.2.1 *
                kaufmanPlaneRot n t.1 t.2.1 t.2.2) * planeRotList tl := by simp [mul_assoc]
          _ = planeRotListInv tl *
              ((-Complex.sin t.2.2) • kaufmanGamma n t.1 +
                Complex.cos t.2.2 • kaufmanGamma n t.2.1) * planeRotList tl := by rw [hc2]
          _ = (-Complex.sin t.2.2) • (planeRotListInv tl * kaufmanGamma n t.1 * planeRotList tl) +
              Complex.cos t.2.2 •
                (planeRotListInv tl * kaufmanGamma n t.2.1 * planeRotList tl) := by
              rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
          _ = _ := by rw [hfix1, hfix2]
    · have ih := planeRotList_conj_mem tl hne_tl hpw.2 t htl
      have hd_dis := hpw.1 t htl
      have hhd1 : kaufmanPlaneRot n hd.1 hd.2.1 (-hd.2.2) * kaufmanGamma n t.1 *
          kaufmanPlaneRot n hd.1 hd.2.1 hd.2.2 = kaufmanGamma n t.1 := by
        simpa using kaufmanPlaneRot_conj_other hhd hd_dis.1.symm hd_dis.2.2.1.symm (-hd.2.2)
      have hhd2 : kaufmanPlaneRot n hd.1 hd.2.1 (-hd.2.2) * kaufmanGamma n t.2.1 *
          kaufmanPlaneRot n hd.1 hd.2.1 hd.2.2 = kaufmanGamma n t.2.1 := by
        simpa using kaufmanPlaneRot_conj_other hhd hd_dis.2.1.symm hd_dis.2.2.2.symm (-hd.2.2)
      simp only [planeRotList, planeRotListInv, List.map_cons, List.prod_cons, List.reverse_cons,
        List.map_append, List.prod_append]
      constructor
      · calc planeRotListInv tl * kaufmanPlaneRot n hd.1 hd.2.1 (-hd.2.2) * kaufmanGamma n t.1 *
              (kaufmanPlaneRot n hd.1 hd.2.1 hd.2.2 * planeRotList tl) =
            planeRotListInv tl *
              (kaufmanPlaneRot n hd.1 hd.2.1 (-hd.2.2) * kaufmanGamma n t.1 *
                kaufmanPlaneRot n hd.1 hd.2.1 hd.2.2) * planeRotList tl := by simp [mul_assoc]
          _ = _ := by rw [hhd1, ih.1]
      · calc planeRotListInv tl * kaufmanPlaneRot n hd.1 hd.2.1 (-hd.2.2) * kaufmanGamma n t.2.1 *
              (kaufmanPlaneRot n hd.1 hd.2.1 hd.2.2 * planeRotList tl) =
            planeRotListInv tl *
              (kaufmanPlaneRot n hd.1 hd.2.1 (-hd.2.2) * kaufmanGamma n t.2.1 *
                kaufmanPlaneRot n hd.1 hd.2.1 hd.2.2) * planeRotList tl := by simp [mul_assoc]
          _ = _ := by rw [hhd2, ih.2]

private lemma kaufmanLinearGamma_two {n : ℕ} {O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ}
    {k a b : Fin (2 * n)} (hab : a ≠ b) (c₁ c₂ : ℂ)
    (hrow : ∀ j : Fin (2 * n), O k j = if j = a then c₁ else if j = b then c₂ else 0) :
    kaufmanLinearGamma n O k = c₁ • kaufmanGamma n a + c₂ • kaufmanGamma n b := by
  change ∑ j : Fin (2 * n), O k j • kaufmanGamma n j = _
  have hsum : ∑ j : Fin (2 * n), O k j • kaufmanGamma n j =
      ∑ j : Fin (2 * n),
        ((if j = a then c₁ • kaufmanGamma n j else 0) +
          if j = b then c₂ • kaufmanGamma n j else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrow j]
    by_cases hja : j = a
    · subst hja; simp [hab]
    · by_cases hjb : j = b
      · subst hjb; simp [hab.symm]
      · simp [hja, hjb]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- $2 \times 2$ hyperbolic rotation block
$R_\theta = \begin{pmatrix} \cosh\theta & i \sinh\theta \\ -i \sinh\theta & \cosh\theta
\end{pmatrix}$. -/
noncomputable def kaufmanRot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cosh θ : ℂ), I * (Real.sinh θ : ℂ);
     -I * (Real.sinh θ : ℂ), (Real.cosh θ : ℂ)]

/-- Definitional expansion of `kaufmanRot2`. -/
theorem kaufmanRot2_def (θ : ℝ) :
    kaufmanRot2 θ =
      !![(Real.cosh θ : ℂ), I * (Real.sinh θ : ℂ);
         -I * (Real.sinh θ : ℂ), (Real.cosh θ : ℂ)] := by
  rfl

/-- Block-diagonal $2n \times 2n$ rotation matrix $\bigoplus_{r=0}^{n-1} R_{\gamma_r}$ lifted by
`kaufmanDiagSpin n γ`. -/
noncomputable def kaufmanDiagRot (n : ℕ) (γ : Fin n → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  Matrix.of fun i j ↦
    if i.val / 2 = j.val / 2 then
      kaufmanRot2 (γ ⟨i.val / 2, by omega⟩) ⟨i.val % 2, Nat.mod_lt _ two_pos⟩
        ⟨j.val % 2, Nat.mod_lt _ two_pos⟩
    else 0

/-- Block-coordinate evaluation of `kaufmanDiagRot`. -/
@[simp]
theorem kaufmanDiagRot_block (n : ℕ) (γ : Fin n → ℝ) (r s : Fin n) (p q : Fin 2) :
    kaufmanDiagRot n γ ⟨2 * r.val + p.val, by omega⟩ ⟨2 * s.val + q.val, by omega⟩ =
      if r = s then kaufmanRot2 (γ r) p q else 0 := by
  have hdr : (2 * r.val + p.val) / 2 = r.val := by omega
  have hds : (2 * s.val + q.val) / 2 = s.val := by omega
  have hmr : (2 * r.val + p.val) % 2 = p.val := by omega
  have hms : (2 * s.val + q.val) % 2 = q.val := by omega
  simp only [kaufmanDiagRot, Matrix.of_apply, hdr, hds, hmr, hms, Fin.eta]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hval : r.val ≠ s.val := fun h ↦ hrs (Fin.ext h)
    simp [hrs, hval]

/-- `kaufmanDiagSpin n γ` is a spinor lift of `kaufmanDiagRot n γ`. -/
theorem isKaufmanSpinLift_kaufmanDiagSpin (n : ℕ) (γ : Fin n → ℝ) :
    IsKaufmanSpinLift n (kaufmanDiagRot n γ)
      (kaufmanDiagSpin n γ) (kaufmanDiagSpin n fun r ↦ -γ r) := by
  let l : List (Fin (2 * n) × Fin (2 * n) × ℂ) :=
    (List.finRange n).map fun r : Fin n ↦
      (⟨2 * r.val, by omega⟩, ⟨2 * r.val + 1, by omega⟩, (γ r : ℂ) * I)
  have hne : ∀ t ∈ l, t.1 ≠ t.2.1 := by
    intro t ht; rcases List.mem_map.mp ht with ⟨r, _, rfl⟩
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hpw : l.Pairwise (fun t u ↦ t.1 ≠ u.1 ∧ t.1 ≠ u.2.1 ∧ t.2.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange n).imp fun {r s} hrs ↦ ?_
    rw [Fin.lt_def] at hrs
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  have hS : planeRotList l = kaufmanDiagSpin n γ := by
    simp only [planeRotList, l, List.map_map, Function.comp_def, kaufmanDiagSpin_def,
      List.ofFn_eq_map]
  have hSinv : planeRotListInv l = kaufmanDiagSpin n (fun r ↦ -γ r) := by
    have hL : planeRotListInv l * kaufmanDiagSpin n γ = 1 := by
      rw [← hS]; exact planeRotList_inv_mul l hne
    calc planeRotListInv l =
        planeRotListInv l * (kaufmanDiagSpin n γ * kaufmanDiagSpin n fun r ↦ -γ r) := by
          rw [kaufmanDiagSpin_mul_neg, mul_one]
      _ = (planeRotListInv l * kaufmanDiagSpin n γ) * kaufmanDiagSpin n (fun r ↦ -γ r) := by
          rw [mul_assoc]
      _ = kaufmanDiagSpin n (fun r ↦ -γ r) := by rw [hL, one_mul]
  refine ⟨kaufmanDiagSpin_mul_neg n γ, ?_, ?_⟩
  · simpa using kaufmanDiagSpin_mul_neg n (fun r ↦ -γ r)
  · intro k
    rw [← hS, ← hSinv]
    let r : Fin n := ⟨k.val / 2, by omega⟩
    let t : Fin (2 * n) × Fin (2 * n) × ℂ :=
      (⟨2 * r.val, by omega⟩, ⟨2 * r.val + 1, by omega⟩, (γ r : ℂ) * I)
    have ht_mem : t ∈ l := List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
    have hconj := planeRotList_conj_mem l hne hpw t ht_mem
    have htr_ne : t.1 ≠ t.2.1 := hne t ht_mem
    by_cases hmod : k.val % 2 = 0
    · have hk_eq : k = t.1 := Fin.ext (by dsimp only [t, r]; omega)
      rw [hk_eq, hconj.1]
      symm
      refine kaufmanLinearGamma_two htr_ne _ _ fun j ↦ ?_
      have hcos : Complex.cos t.2.2 = (Real.cosh (γ r) : ℂ) := by
        dsimp only [t]; rw [Complex.cos_mul_I, ← Complex.ofReal_cosh]
      have hsin : Complex.sin t.2.2 = I * (Real.sinh (γ r) : ℂ) := by
        dsimp only [t]; rw [Complex.sin_mul_I, ← Complex.ofReal_sinh, mul_comm]
      have hdiv0 : t.1.val / 2 = r.val := by dsimp only [t]; omega
      have hmod0 : t.1.val % 2 = 0 := by dsimp only [t]; omega
      simp only [kaufmanDiagRot, Matrix.of_apply, hdiv0, hmod0, Fin.eta, kaufmanRot2, hcos, hsin]
      by_cases hj1 : j = t.1
      · subst hj1; simp [hdiv0, hmod0]
      · by_cases hj2 : j = t.2.1
        · subst hj2
          have hd2 : t.2.1.val / 2 = r.val := by dsimp only [t]; omega
          have hm2 : t.2.1.val % 2 = 1 := by dsimp only [t]; omega
          simp [hj1, hd2, hm2]
        · have hdj : r.val ≠ j.val / 2 := by
            intro heq
            by_cases hjm : j.val % 2 = 0
            · exact hj1 (Fin.ext (by dsimp only [t]; omega))
            · exact hj2 (Fin.ext (by dsimp only [t]; omega))
          simp [hj1, hj2, hdj]
    · have hk_eq : k = t.2.1 := Fin.ext (by dsimp only [t, r]; omega)
      rw [hk_eq, hconj.2]
      symm
      refine kaufmanLinearGamma_two htr_ne _ _ fun j ↦ ?_
      have hcos : Complex.cos t.2.2 = (Real.cosh (γ r) : ℂ) := by
        dsimp only [t]; rw [Complex.cos_mul_I, ← Complex.ofReal_cosh]
      have hsin : -Complex.sin t.2.2 = -I * (Real.sinh (γ r) : ℂ) := by
        dsimp only [t]; rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]; ring
      have hdiv1 : t.2.1.val / 2 = r.val := by dsimp only [t]; omega
      have hmod1 : t.2.1.val % 2 = 1 := by dsimp only [t]; omega
      simp only [kaufmanDiagRot, Matrix.of_apply, hdiv1, hmod1, Fin.eta, kaufmanRot2, hcos, hsin]
      by_cases hj1 : j = t.1
      · subst hj1
        have hd0 : t.1.val / 2 = r.val := by dsimp only [t]; omega
        have hm0 : t.1.val % 2 = 0 := by dsimp only [t]; omega
        simp [hd0, hm0]
      · by_cases hj2 : j = t.2.1
        · subst hj2; simp [hj1, hdiv1, hmod1]
        · have hdj : r.val ≠ j.val / 2 := by
            intro heq
            by_cases hjm : j.val % 2 = 0
            · exact hj1 (Fin.ext (by dsimp only [t]; omega))
            · exact hj2 (Fin.ext (by dsimp only [t]; omega))
          simp [hj1, hj2, hdj]

/-- Half-step $2n \times 2n$ block-diagonal matrix
$R_{\bar{b}} = \bigoplus_{r=0}^{n-1} R_{\bar{b}}$. -/
noncomputable def kaufmanRbRot (n : ℕ) (bDual : ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  kaufmanDiagRot n (fun _ ↦ bDual)

/-- Explicit sector intra-row $2n \times 2n$ rotation matrix $R_{2a}^\pm$ lifted by
`kaufmanVaSector n pos a`, written in uniform $2 \times 2$ block form valid for all $n \ge 1$. -/
noncomputable def kaufmanRaRot (n : ℕ) (pos : Bool) (a : ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  if hn : 1 ≤ n then
    Matrix.of fun i j ↦
      let r : Fin n := ⟨i.val / 2, by omega⟩
      let s : Fin n := ⟨j.val / 2, by omega⟩
      let p : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ two_pos⟩
      let q : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ two_pos⟩
      (if s = r ∧ p = q then (Real.cosh (2 * a) : ℂ) else 0) +
      (if s = finNext r ∧ p = 1 ∧ q = 0 then
        (if r.val + 1 = n ∧ pos then -I * (Real.sinh (2 * a) : ℂ)
         else I * (Real.sinh (2 * a) : ℂ)) else 0) +
      (if r = finNext s ∧ p = 0 ∧ q = 1 then
        (if s.val + 1 = n ∧ pos then I * (Real.sinh (2 * a) : ℂ)
         else -I * (Real.sinh (2 * a) : ℂ)) else 0)
  else 1

private lemma kaufmanRaRot_block {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (a : ℝ)
    (r s : Fin n) (p q : Fin 2) :
    kaufmanRaRot n pos a ⟨2 * r.val + p.val, by omega⟩ ⟨2 * s.val + q.val, by omega⟩ =
      (if s = r ∧ p = q then (Real.cosh (2 * a) : ℂ) else 0) +
      (if s = finNext r ∧ p = 1 ∧ q = 0 then
        (if r.val + 1 = n ∧ pos then -I * (Real.sinh (2 * a) : ℂ)
         else I * (Real.sinh (2 * a) : ℂ)) else 0) +
      (if r = finNext s ∧ p = 0 ∧ q = 1 then
        (if s.val + 1 = n ∧ pos then I * (Real.sinh (2 * a) : ℂ)
         else -I * (Real.sinh (2 * a) : ℂ)) else 0) := by
  unfold kaufmanRaRot
  have hdr : (2 * r.val + p.val) / 2 = r.val := by omega
  have hds : (2 * s.val + q.val) / 2 = s.val := by omega
  have hmr : (2 * r.val + p.val) % 2 = p.val := by omega
  have hms : (2 * s.val + q.val) % 2 = q.val := by omega
  simp only [hn, ↓reduceDIte, Matrix.of_apply, hdr, hds, hmr, hms, Fin.eta]

/-- `kaufmanVaSector n pos a` is a spinor lift of `kaufmanRaRot n pos a` (with inverse
`kaufmanVaSector n pos (-a)`) for $n \ge 1$. -/
theorem isKaufmanSpinLift_kaufmanVaSector {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (a : ℝ) :
    IsKaufmanSpinLift n (kaufmanRaRot n pos a)
      (kaufmanVaSector n pos a) (kaufmanVaSector n pos (-a)) := by
  let lInt : List (Fin (2 * n) × Fin (2 * n) × ℂ) :=
    (List.finRange (n - 1)).map fun r : Fin (n - 1) ↦
      (⟨2 * r.val + 1, by omega⟩, ⟨2 * r.val + 2, by omega⟩, 2 * (a : ℂ) * I)
  let bdry : Fin (2 * n) × Fin (2 * n) × ℂ :=
    (⟨0, by omega⟩, ⟨2 * n - 1, by omega⟩, (if pos then (2 : ℂ) else -2) * (a : ℂ) * I)
  let l : List (Fin (2 * n) × Fin (2 * n) × ℂ) := lInt ++ [bdry]
  have hne : ∀ t ∈ l, t.1 ≠ t.2.1 := by
    intro t ht
    rcases List.mem_append.mp ht with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨r, _, rfl⟩
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · rcases List.mem_singleton.mp h2 with rfl
      intro h; have := congrArg Fin.val h; dsimp only [bdry] at this; omega
  have hpw : l.Pairwise (fun t u ↦ t.1 ≠ u.1 ∧ t.1 ≠ u.2.1 ∧ t.2.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1) := by
    rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange (n - 1)).imp fun {r s} hrs ↦ ?_
      rw [Fin.lt_def] at hrs
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    · intro t ht u hu
      rcases List.mem_map.mp ht with ⟨r, _, rfl⟩
      rcases List.mem_singleton.mp hu with rfl
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (intro h; have := congrArg Fin.val h; dsimp only [bdry] at this; omega)
  have hS : planeRotList l = kaufmanVaSector n pos a := by
    rw [kaufmanVaSector_of_one_le hn]
    simp only [planeRotList, l, lInt, bdry, List.map_append, List.prod_append, List.map_map,
      List.map_singleton, List.prod_singleton, Function.comp_def, List.ofFn_eq_map]
  have hcomm_list : ∀ t u : Fin (2 * n) × Fin (2 * n) × ℂ,
      t.1 ≠ u.1 → t.1 ≠ u.2.1 → t.2.1 ≠ u.1 → t.2.1 ≠ u.2.1 →
      Commute (kaufmanPlaneRot n t.1 t.2.1 (-t.2.2)) (kaufmanPlaneRot n u.1 u.2.1 (-u.2.2)) := by
    intro t u h1 h2 h3 h4
    have hgg : Commute (kaufmanGamma n t.1 * kaufmanGamma n t.2.1)
        (kaufmanGamma n u.1 * kaufmanGamma n u.2.1) := by
      rw [Commute, SemiconjBy]
      calc _ = kaufmanGamma n t.1 * (kaufmanGamma n t.2.1 * kaufmanGamma n u.1) *
            kaufmanGamma n u.2.1 := by simp [mul_assoc]
        _ = -((kaufmanGamma n t.1 * kaufmanGamma n u.1) *
            (kaufmanGamma n t.2.1 * kaufmanGamma n u.2.1)) := by
            rw [kaufmanGamma_mul_of_ne h3]; simp [mul_assoc]
        _ = kaufmanGamma n u.1 * (kaufmanGamma n t.1 *
            (kaufmanGamma n t.2.1 * kaufmanGamma n u.2.1)) := by
            rw [kaufmanGamma_mul_of_ne h1]; simp [mul_assoc]
        _ = -(kaufmanGamma n u.1 * ((kaufmanGamma n t.1 * kaufmanGamma n u.2.1) *
            kaufmanGamma n t.2.1)) := by rw [kaufmanGamma_mul_of_ne h4]; simp [mul_assoc]
        _ = _ := by rw [kaufmanGamma_mul_of_ne h2]; simp [mul_assoc]
    rw [kaufmanPlaneRot_def, kaufmanPlaneRot_def]
    exact ((Commute.one_left _).smul_left _ |>.add_left
        ((Commute.one_right _).smul_left _)).smul_right _ |>.add_right
      (((Commute.one_left _).smul_left _ |>.add_left (hgg.smul_left _)).smul_right _)
  have hrev_eq : ∀ xs : List (Fin (2 * n) × Fin (2 * n) × ℂ),
      xs.Pairwise (fun t u ↦ t.1 ≠ u.1 ∧ t.1 ≠ u.2.1 ∧ t.2.1 ≠ u.1 ∧ t.2.1 ≠ u.2.1) →
      planeRotListInv xs = (xs.map fun t ↦ kaufmanPlaneRot n t.1 t.2.1 (-t.2.2)).prod := by
    intro xs hxs
    induction xs with
    | nil => simp [planeRotListInv]
    | cons hd tl ih =>
      rw [List.pairwise_cons] at hxs
      simp only [planeRotListInv, List.reverse_cons, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons]
      rw [show (tl.reverse.map fun t ↦ kaufmanPlaneRot n t.1 t.2.1 (-t.2.2)).prod =
          (tl.map fun t ↦ kaufmanPlaneRot n t.1 t.2.1 (-t.2.2)).prod from ih hxs.2]
      refine Commute.list_prod_left _ _ fun A hA ↦ ?_
      rcases List.mem_map.mp hA with ⟨u, hu, rfl⟩
      have hd_u := hxs.1 u hu
      exact (hcomm_list hd u hd_u.1 hd_u.2.1 hd_u.2.2.1 hd_u.2.2.2).symm
  have hSinv : planeRotListInv l = kaufmanVaSector n pos (-a) := by
    rw [hrev_eq l hpw, kaufmanVaSector_of_one_le hn]
    simp only [l, lInt, bdry, List.map_append, List.prod_append, List.map_map, List.map_singleton,
      List.prod_singleton, Function.comp_def, List.ofFn_eq_map]
    congr 1
    · refine congrArg List.prod (List.map_congr_left fun r _ ↦ ?_)
      congr 1; push_cast; ring
    · congr 1
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_neg]; ring
      · simp only [↓reduceIte, Complex.ofReal_neg]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← hS, ← hSinv]; exact planeRotList_mul_inv l hne
  · rw [← hS, ← hSinv]; exact planeRotList_inv_mul l hne
  · intro k
    rw [← hS, ← hSinv]
    by_cases hk0 : k.val = 0
    · have hkeq : k = bdry.1 := Fin.ext hk0
      have hconj := (planeRotList_conj_mem l hne hpw bdry
        (List.mem_append_right _ List.mem_cons_self)).1
      rw [hkeq, hconj]
      symm
      refine kaufmanLinearGamma_two (hne bdry (List.mem_append_right _ List.mem_cons_self))
        _ _ fun j ↦ ?_
      have hcos : Complex.cos bdry.2.2 = (Real.cosh (2 * a) : ℂ) := by
        dsimp only [bdry]; cases pos
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (-2 : ℂ) * (a : ℂ) * I = ((-2 * a : ℝ) : ℂ) * I by push_cast; ring,
            Complex.cos_mul_I, ← Complex.ofReal_cosh, show (-2 * a : ℝ) = -(2 * a) by ring,
            Real.cosh_neg]
        · simp only [↓reduceIte]
          rw [show (2 : ℂ) * (a : ℂ) * I = ((2 * a : ℝ) : ℂ) * I by push_cast; ring,
            Complex.cos_mul_I, ← Complex.ofReal_cosh]
      have hsin : Complex.sin bdry.2.2 =
          if pos then I * (Real.sinh (2 * a) : ℂ) else -I * (Real.sinh (2 * a) : ℂ) := by
        dsimp only [bdry]; cases pos
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (-2 : ℂ) * (a : ℂ) * I = ((-2 * a : ℝ) : ℂ) * I by push_cast; ring,
            Complex.sin_mul_I, ← Complex.ofReal_sinh, show (-2 * a : ℝ) = -(2 * a) by ring,
            Real.sinh_neg, Complex.ofReal_neg]; ring
        · simp only [↓reduceIte]
          rw [show (2 : ℂ) * (a : ℂ) * I = ((2 * a : ℝ) : ℂ) * I by push_cast; ring,
            Complex.sin_mul_I, ← Complex.ofReal_sinh]; ring
      have hjeval := kaufmanRaRot_block hn pos a ⟨0, by omega⟩ ⟨j.val / 2, by omega⟩
        0 ⟨j.val % 2, Nat.mod_lt _ two_pos⟩
      have hleft : (⟨2 * 0 + (0 : Fin 2).val, by omega⟩ : Fin (2 * n)) = bdry.1 := rfl
      have hright : (⟨2 * (j.val / 2) + j.val % 2, by omega⟩ : Fin (2 * n)) = j :=
        Fin.ext (by dsimp only; omega)
      rw [hleft, hright] at hjeval
      rw [hjeval, hcos, hsin]
      by_cases hj0 : j = bdry.1
      · subst hj0
        have hs0 : (⟨bdry.1.val / 2, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp [bdry])
        have hq0 : (⟨bdry.1.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 := Fin.ext (by simp [bdry])
        simp [hs0, hq0]
      · by_cases hjL : j = bdry.2.1
        · subst hjL
          have hsL : (⟨bdry.2.1.val / 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            Fin.ext (by dsimp only [bdry]; omega)
          have hq1 : (⟨bdry.2.1.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 :=
            Fin.ext (by dsimp only [bdry]; omega)
          have hfn : (⟨0, by omega⟩ : Fin n) = finNext ⟨n - 1, by omega⟩ :=
            Fin.ext (by simp [finNext_val, show n - 1 + 1 = n by omega])
          have hn1 : bdry.2.1.val / 2 + 1 = n := by dsimp only [bdry]; omega
          simp only [hj0, ↓reduceIte, hsL, hq1, Fin.zero_ne_one, and_false, false_and, hfn,
            and_self, hn1, true_and, zero_add, add_zero]
        · have hno1 : ¬((⟨j.val / 2, by omega⟩ : Fin n) = ⟨0, by omega⟩ ∧
              (0 : Fin 2) = ⟨j.val % 2, Nat.mod_lt _ two_pos⟩) := by
            rintro ⟨h1, h2⟩
            have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
            dsimp only at hv1 hv2
            exact hj0 (Fin.ext (by dsimp only [bdry]; omega))
          have hno3 : ¬((⟨0, by omega⟩ : Fin n) = finNext ⟨j.val / 2, by omega⟩ ∧
              (⟨j.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1) := by
            rintro ⟨hfn, hq1⟩
            have hv := congrArg Fin.val hfn; simp only [finNext_val] at hv
            have hvq := congrArg Fin.val hq1; dsimp only at hvq
            by_cases hlt : j.val / 2 + 1 < n
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · exact hjL (Fin.ext (by dsimp only [bdry]; omega))
          simp only [hj0, hjL, hno1, Fin.zero_ne_one, and_false, false_and, true_and, hno3,
            ↓reduceIte, add_zero]
    · by_cases hkL : k.val = 2 * n - 1
      · have hkeq : k = bdry.2.1 := Fin.ext hkL
        have hconj := (planeRotList_conj_mem l hne hpw bdry
          (List.mem_append_right _ List.mem_cons_self)).2
        rw [hkeq, hconj]
        symm
        refine kaufmanLinearGamma_two (hne bdry (List.mem_append_right _ List.mem_cons_self))
          _ _ fun j ↦ ?_
        have hcos : Complex.cos bdry.2.2 = (Real.cosh (2 * a) : ℂ) := by
          dsimp only [bdry]; cases pos
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show (-2 : ℂ) * (a : ℂ) * I = ((-2 * a : ℝ) : ℂ) * I by push_cast; ring,
              Complex.cos_mul_I, ← Complex.ofReal_cosh, show (-2 * a : ℝ) = -(2 * a) by ring,
              Real.cosh_neg]
          · simp only [↓reduceIte]
            rw [show (2 : ℂ) * (a : ℂ) * I = ((2 * a : ℝ) : ℂ) * I by push_cast; ring,
              Complex.cos_mul_I, ← Complex.ofReal_cosh]
        have hnsin : -Complex.sin bdry.2.2 =
            if pos then -I * (Real.sinh (2 * a) : ℂ) else I * (Real.sinh (2 * a) : ℂ) := by
          dsimp only [bdry]; cases pos
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [show (-2 : ℂ) * (a : ℂ) * I = ((-2 * a : ℝ) : ℂ) * I by push_cast; ring,
              Complex.sin_mul_I, ← Complex.ofReal_sinh, show (-2 * a : ℝ) = -(2 * a) by ring,
              Real.sinh_neg, Complex.ofReal_neg]; ring
          · simp only [↓reduceIte]
            rw [show (2 : ℂ) * (a : ℂ) * I = ((2 * a : ℝ) : ℂ) * I by push_cast; ring,
              Complex.sin_mul_I, ← Complex.ofReal_sinh]; ring
        have hjeval := kaufmanRaRot_block hn pos a ⟨n - 1, by omega⟩ ⟨j.val / 2, by omega⟩
          1 ⟨j.val % 2, Nat.mod_lt _ two_pos⟩
        have hleft : (⟨2 * (n - 1) + (1 : Fin 2).val, by omega⟩ : Fin (2 * n)) = bdry.2.1 :=
          Fin.ext (by dsimp only [bdry]; omega)
        have hright : (⟨2 * (j.val / 2) + j.val % 2, by omega⟩ : Fin (2 * n)) = j :=
          Fin.ext (by dsimp only; omega)
        rw [hleft, hright] at hjeval
        rw [hjeval, hcos, hnsin]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        by_cases hj0 : j = bdry.1
        · subst hj0
          have hs0 : (⟨bdry.1.val / 2, by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
            Fin.ext (by simp [bdry])
          have hq0 : (⟨bdry.1.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 :=
            Fin.ext (by simp [bdry])
          have hfn : (⟨0, by omega⟩ : Fin n) = finNext ⟨n - 1, by omega⟩ :=
            Fin.ext (by simp [finNext_val, show n - 1 + 1 = n by omega])
          have hn1 : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by dsimp only; omega
          simp only [↓reduceIte, hs0, hq0, h10, and_false, false_and, hfn, and_self, hn1,
            true_and, zero_add, add_zero]
        · by_cases hjL : j = bdry.2.1
          · subst hjL
            have hsL : (⟨bdry.2.1.val / 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
              Fin.ext (by dsimp only [bdry]; omega)
            have hq1 : (⟨bdry.2.1.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 :=
              Fin.ext (by dsimp only [bdry]; omega)
            simp [hj0, hsL, hq1]
          · have hno1 : ¬((⟨j.val / 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ ∧
                (1 : Fin 2) = ⟨j.val % 2, Nat.mod_lt _ two_pos⟩) := by
              rintro ⟨h1, h2⟩
              have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
              dsimp only at hv1 hv2
              exact hjL (Fin.ext (by dsimp only [bdry]; omega))
            have hno2 : ¬((⟨j.val / 2, by omega⟩ : Fin n) = finNext ⟨n - 1, by omega⟩ ∧
                (⟨j.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0) := by
              rintro ⟨hfn, hq0⟩
              have hv := congrArg Fin.val hfn
              simp only [finNext_val, show n - 1 + 1 = n by omega, Nat.mod_self] at hv
              have hvq := congrArg Fin.val hq0; dsimp only at hvq
              exact hj0 (Fin.ext (by dsimp only [bdry]; omega))
            simp only [hj0, hjL, hno1, h10, and_false, false_and, true_and, hno2, ↓reduceIte,
              add_zero]
      · let r : Fin (n - 1) := ⟨(k.val - 1) / 2, by omega⟩
        let t : Fin (2 * n) × Fin (2 * n) × ℂ :=
          (⟨2 * r.val + 1, by omega⟩, ⟨2 * r.val + 2, by omega⟩, 2 * (a : ℂ) * I)
        have ht_mem : t ∈ l :=
          List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
        have hconj := planeRotList_conj_mem l hne hpw t ht_mem
        have htr_ne : t.1 ≠ t.2.1 := hne t ht_mem
        have hcos : Complex.cos t.2.2 = (Real.cosh (2 * a) : ℂ) := by
          dsimp only [t]
          rw [show 2 * (a : ℂ) * I = ((2 * a : ℝ) : ℂ) * I by push_cast; ring,
            Complex.cos_mul_I, ← Complex.ofReal_cosh]
        have hsin : Complex.sin t.2.2 = I * (Real.sinh (2 * a) : ℂ) := by
          dsimp only [t]
          rw [show 2 * (a : ℂ) * I = ((2 * a : ℝ) : ℂ) * I by push_cast; ring,
            Complex.sin_mul_I, ← Complex.ofReal_sinh, mul_comm]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        by_cases hmod : k.val % 2 = 1
        · have hk_eq : k = t.1 := Fin.ext (by dsimp only [t, r]; omega)
          rw [hk_eq, hconj.1]
          symm
          refine kaufmanLinearGamma_two htr_ne _ _ fun j ↦ ?_
          have hjeval := kaufmanRaRot_block hn pos a ⟨r.val, by omega⟩ ⟨j.val / 2, by omega⟩
            1 ⟨j.val % 2, Nat.mod_lt _ two_pos⟩
          have hleft : (⟨2 * r.val + (1 : Fin 2).val, by omega⟩ : Fin (2 * n)) = t.1 := rfl
          have hright : (⟨2 * (j.val / 2) + j.val % 2, by omega⟩ : Fin (2 * n)) = j :=
            Fin.ext (by dsimp only; omega)
          rw [hleft, hright] at hjeval
          rw [hjeval, hcos, hsin]
          have hrne : (⟨r.val, by omega⟩ : Fin n).val + 1 ≠ n := by dsimp only; omega
          have hfn_r : finNext (⟨r.val, by omega⟩ : Fin n) = ⟨r.val + 1, by omega⟩ :=
            Fin.ext (by simp [finNext_val, Nat.mod_eq_of_lt (by omega : r.val + 1 < n)])
          by_cases hj1 : j = t.1
          · subst hj1
            have hs1 : (⟨t.1.val / 2, by omega⟩ : Fin n) = ⟨r.val, by omega⟩ :=
              Fin.ext (by dsimp only [t]; omega)
            have hq1 : (⟨t.1.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 :=
              Fin.ext (by dsimp only [t]; omega)
            simp [hs1, hq1]
          · by_cases hj2 : j = t.2.1
            · subst hj2
              have hs2 : (⟨t.2.1.val / 2, by omega⟩ : Fin n) = ⟨r.val + 1, by omega⟩ :=
                Fin.ext (by dsimp only [t]; omega)
              have hq0 : (⟨t.2.1.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 :=
                Fin.ext (by dsimp only [t]; omega)
              simp only [hj1, ↓reduceIte, hs2, hq0, h10, and_false, false_and, hfn_r, and_self,
                hrne, zero_add, add_zero]
            · have hno1 : ¬((⟨j.val / 2, by omega⟩ : Fin n) = ⟨r.val, by omega⟩ ∧
                  (1 : Fin 2) = ⟨j.val % 2, Nat.mod_lt _ two_pos⟩) := by
                rintro ⟨h1, h2⟩
                have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
                dsimp only at hv1 hv2
                exact hj1 (Fin.ext (by dsimp only [t]; omega))
              have hno2 : ¬((⟨j.val / 2, by omega⟩ : Fin n) = finNext ⟨r.val, by omega⟩ ∧
                  (⟨j.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0) := by
                rintro ⟨hfn, hq0⟩
                rw [hfn_r] at hfn
                have hv1 := congrArg Fin.val hfn; have hv2 := congrArg Fin.val hq0
                dsimp only at hv1 hv2
                exact hj2 (Fin.ext (by dsimp only [t]; omega))
              simp only [hj1, hj2, hno1, h10, and_false, false_and, true_and, hno2, ↓reduceIte,
                add_zero]
        · have hk_eq : k = t.2.1 := Fin.ext (by dsimp only [t, r]; omega)
          rw [hk_eq, hconj.2]
          symm
          refine kaufmanLinearGamma_two htr_ne _ _ fun j ↦ ?_
          have hjeval := kaufmanRaRot_block hn pos a ⟨r.val + 1, by omega⟩ ⟨j.val / 2, by omega⟩
            0 ⟨j.val % 2, Nat.mod_lt _ two_pos⟩
          have hleft : (⟨2 * (r.val + 1) + (0 : Fin 2).val, by omega⟩ : Fin (2 * n)) = t.2.1 :=
            Fin.ext (by dsimp only [t]; omega)
          have hright : (⟨2 * (j.val / 2) + j.val % 2, by omega⟩ : Fin (2 * n)) = j :=
            Fin.ext (by dsimp only; omega)
          rw [hleft, hright] at hjeval
          rw [hjeval, hcos, show -Complex.sin t.2.2 = -I * (Real.sinh (2 * a) : ℂ) by
            rw [hsin]; ring]
          have hfn_r : finNext (⟨r.val, by omega⟩ : Fin n) = ⟨r.val + 1, by omega⟩ :=
            Fin.ext (by simp [finNext_val, Nat.mod_eq_of_lt (by omega : r.val + 1 < n)])
          by_cases hj1 : j = t.1
          · subst hj1
            have hs1 : (⟨t.1.val / 2, by omega⟩ : Fin n) = ⟨r.val, by omega⟩ :=
              Fin.ext (by dsimp only [t]; omega)
            have hq1 : (⟨t.1.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 :=
              Fin.ext (by dsimp only [t]; omega)
            have ht1ne : t.1.val / 2 + 1 ≠ n := by dsimp only [t]; omega
            simp only [↓reduceIte, hs1, hq1, Fin.zero_ne_one, and_false, false_and, hfn_r,
              and_self, ht1ne, zero_add]
          · by_cases hj2 : j = t.2.1
            · subst hj2
              have hs2 : (⟨t.2.1.val / 2, by omega⟩ : Fin n) = ⟨r.val + 1, by omega⟩ :=
                Fin.ext (by dsimp only [t]; omega)
              have hq0 : (⟨t.2.1.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 :=
                Fin.ext (by dsimp only [t]; omega)
              simp [hj1, hs2, hq0]
            · have hno1 : ¬((⟨j.val / 2, by omega⟩ : Fin n) = ⟨r.val + 1, by omega⟩ ∧
                  (0 : Fin 2) = ⟨j.val % 2, Nat.mod_lt _ two_pos⟩) := by
                rintro ⟨h1, h2⟩
                have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
                dsimp only at hv1 hv2
                exact hj2 (Fin.ext (by dsimp only [t]; omega))
              have hno3 : ¬((⟨r.val + 1, by omega⟩ : Fin n) = finNext ⟨j.val / 2, by omega⟩ ∧
                  (⟨j.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1) := by
                rintro ⟨hfn, hq1⟩
                have hs_eq : (⟨j.val / 2, by omega⟩ : Fin n) = ⟨r.val, by omega⟩ :=
                  (finNext_bijective n).1 (hfn.symm.trans hfn_r.symm)
                have hv1 := congrArg Fin.val hs_eq; have hv2 := congrArg Fin.val hq1
                dsimp only at hv1 hv2
                exact hj1 (Fin.ext (by dsimp only [t]; omega))
              simp only [hj1, hj2, hno1, Fin.zero_ne_one, and_false, false_and, true_and, hno3,
                ↓reduceIte, add_zero]

/-- Symmetrized $2n \times 2n$ sector rotation matrix
$V_0^\pm = R_{\bar{b}} R_{2a}^\pm R_{\bar{b}}$. -/
noncomputable def kaufmanV0Rot (n : ℕ) (pos : Bool) (a bDual : ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  kaufmanRbRot n bDual * kaufmanRaRot n pos a * kaufmanRbRot n bDual

/-- **Spinor lift of the symmetrized transfer operator**: `kaufmanV0Spin n pos a bDual` lifts
`kaufmanV0Rot n pos a bDual` for $n \ge 1$. -/
theorem isKaufmanSpinLift_kaufmanV0Spin {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (a bDual : ℝ) :
    IsKaufmanSpinLift n (kaufmanV0Rot n pos a bDual)
      (kaufmanV0Spin n pos a bDual) (kaufmanV0Spin n pos (-a) (-bDual)) := by
  rw [kaufmanV0Spin_def, kaufmanV0Spin_def]
  unfold kaufmanV0Rot kaufmanRbRot
  have hb := isKaufmanSpinLift_kaufmanDiagSpin n (fun _ ↦ bDual)
  have ha := isKaufmanSpinLift_kaufmanVaSector hn pos a
  have hcomb := (hb.mul ha).mul hb
  simpa only [kaufmanVbHalf_def, mul_assoc] using hcomb

/-! ### 2. Block-Circulant Structure & Momentum Matrix $M_k$ (L4382–4458) -/

/-- Diagonal $2 \times 2$ block $A = \cosh(2a) R_{2\bar{b}}$ of $V_0^\pm$. -/
noncomputable def kaufmanBlockA (a bDual : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cosh (2 * a) : ℂ) • kaufmanRot2 (2 * bDual)

/-- Off-diagonal $2 \times 2$ block
$B = \sinh(2a)\begin{pmatrix}-\frac{1}{2}\sinh 2\bar{b} & -i\sinh^2\bar{b} \\
i\cosh^2\bar{b} & -\frac{1}{2}\sinh 2\bar{b}\end{pmatrix}$ of $V_0^\pm$. -/
noncomputable def kaufmanBlockB (a bDual : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sinh (2 * a) : ℂ) •
    !![-((Real.sinh (2 * bDual) / 2 : ℝ) : ℂ), -I * ((Real.sinh bDual ^ 2 : ℝ) : ℂ);
       I * ((Real.cosh bDual ^ 2 : ℝ) : ℂ), -((Real.sinh (2 * bDual) / 2 : ℝ) : ℂ)]

private lemma rot2_mul_rot2 (bDual : ℝ) (p q : Fin 2) :
    ∑ p' : Fin 2, kaufmanRot2 bDual p p' * kaufmanRot2 bDual p' q =
      kaufmanRot2 (2 * bDual) p q := by
  have hsh2 : (Real.sinh (2 * bDual) : ℂ) = 2 * (Real.sinh bDual : ℂ) * (Real.cosh bDual : ℂ) := by
    exact_mod_cast Real.sinh_two_mul bDual
  have hch2 : (Real.cosh (2 * bDual) : ℂ) =
      (Real.cosh bDual : ℂ) ^ 2 + (Real.sinh bDual : ℂ) ^ 2 := by
    exact_mod_cast (by linarith [Real.cosh_two_mul bDual, Real.cosh_sq_sub_sinh_sq bDual] :
      Real.cosh (2 * bDual) = Real.cosh bDual ^ 2 + Real.sinh bDual ^ 2)
  have hI : I * I = -1 := Complex.I_mul_I
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, kaufmanRot2, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hsh2, hch2]
  · linear_combination -(Real.sinh bDual : ℂ) ^ 2 * hI
  · ring
  · ring
  · linear_combination -(Real.sinh bDual : ℂ) ^ 2 * hI

private lemma rot2_mul_e10_mul_rot2 (a bDual : ℝ) (p q : Fin 2) :
    kaufmanRot2 bDual p 1 * (I * (Real.sinh (2 * a) : ℂ)) * kaufmanRot2 bDual 0 q =
      kaufmanBlockB a bDual p q := by
  have hsh2 : (Real.sinh (2 * bDual) : ℂ) = 2 * (Real.sinh bDual : ℂ) * (Real.cosh bDual : ℂ) := by
    exact_mod_cast Real.sinh_two_mul bDual
  have hI : I * I = -1 := Complex.I_mul_I
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.zero_eta, Fin.mk_one, kaufmanRot2, kaufmanBlockB, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow, hsh2]
  · linear_combination (Real.sinh (2 * a) : ℂ) * (Real.sinh bDual : ℂ) * (Real.cosh bDual : ℂ) * hI
  · linear_combination (Real.sinh (2 * a) : ℂ) * (Real.sinh bDual : ℂ) ^ 2 * I * hI
  · ring
  · linear_combination (Real.sinh (2 * a) : ℂ) * (Real.sinh bDual : ℂ) * (Real.cosh bDual : ℂ) * hI

private lemma rot2_mul_e01_mul_rot2 (a bDual : ℝ) (p q : Fin 2) :
    kaufmanRot2 bDual p 0 * (-I * (Real.sinh (2 * a) : ℂ)) * kaufmanRot2 bDual 1 q =
      (kaufmanBlockB a bDual)ᴴ p q := by
  have hsh2 : (Real.sinh (2 * bDual) : ℂ) = 2 * (Real.sinh bDual : ℂ) * (Real.cosh bDual : ℂ) := by
    exact_mod_cast Real.sinh_two_mul bDual
  have hI : I * I = -1 := Complex.I_mul_I
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.zero_eta, Fin.mk_one, kaufmanRot2, kaufmanBlockB, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Complex.star_def, map_mul, map_neg, map_div₀, map_pow,
      map_ofNat, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_pow, hsh2]
  · linear_combination (Real.sinh (2 * a) : ℂ) * (Real.sinh bDual : ℂ) * (Real.cosh bDual : ℂ) * hI
  · ring
  · linear_combination -(Real.sinh (2 * a) : ℂ) * (Real.sinh bDual : ℂ) ^ 2 * I * hI
  · linear_combination (Real.sinh (2 * a) : ℂ) * (Real.sinh bDual : ℂ) * (Real.cosh bDual : ℂ) * hI

/-- **Uniform block-circulant entry formula for $V_0^\pm$** holding for all $n \ge 1$ (including
$n = 1$ and $n = 2$, where boundary and bulk blocks superpose additively). -/
theorem kaufmanV0Rot_block {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (a bDual : ℝ)
    (r s : Fin n) (p q : Fin 2) :
    kaufmanV0Rot n pos a bDual ⟨2 * r.val + p.val, by omega⟩ ⟨2 * s.val + q.val, by omega⟩ =
      (if s = r then kaufmanBlockA a bDual p q else 0) +
      (if s = finNext r then
        (if r.val + 1 = n ∧ pos then -kaufmanBlockB a bDual p q
         else kaufmanBlockB a bDual p q) else 0) +
      (if r = finNext s then
        (if s.val + 1 = n ∧ pos then -(kaufmanBlockB a bDual)ᴴ p q
         else (kaufmanBlockB a bDual)ᴴ p q) else 0) := by
  unfold kaufmanV0Rot
  let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun ⟨t, u⟩ ↦ ⟨2 * t.val + u.val, by omega⟩
      invFun := fun k ↦ (⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ two_pos⟩)
      left_inv := fun ⟨t, u⟩ ↦ by ext <;> dsimp only <;> omega
      right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
  have hmul :
      (kaufmanRbRot n bDual * kaufmanRaRot n pos a * kaufmanRbRot n bDual)
        ⟨2 * r.val + p.val, by omega⟩ ⟨2 * s.val + q.val, by omega⟩ =
      ∑ p' : Fin 2, ∑ q' : Fin 2,
        kaufmanRot2 bDual p p' *
          kaufmanRaRot n pos a ⟨2 * r.val + p'.val, by omega⟩ ⟨2 * s.val + q'.val, by omega⟩ *
          kaufmanRot2 bDual q' q := by
    rw [Matrix.mul_apply, ← Fintype.sum_equiv eIdx
      (fun tu : Fin n × Fin 2 ↦
        (kaufmanRbRot n bDual * kaufmanRaRot n pos a) ⟨2 * r.val + p.val, by omega⟩ (eIdx tu) *
          kaufmanRbRot n bDual (eIdx tu) ⟨2 * s.val + q.val, by omega⟩)
      (fun j : Fin (2 * n) ↦
        (kaufmanRbRot n bDual * kaufmanRaRot n pos a) ⟨2 * r.val + p.val, by omega⟩ j *
          kaufmanRbRot n bDual j ⟨2 * s.val + q.val, by omega⟩)
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · rw [Finset.sum_comm]
      have hterm : ∀ q' : Fin 2,
          (kaufmanRbRot n bDual * kaufmanRaRot n pos a) ⟨2 * r.val + p.val, by omega⟩
              ⟨2 * s.val + q'.val, by omega⟩ *
            kaufmanRbRot n bDual ⟨2 * s.val + q'.val, by omega⟩ ⟨2 * s.val + q.val, by omega⟩ =
          ∑ p' : Fin 2,
            kaufmanRot2 bDual p p' *
              kaufmanRaRot n pos a ⟨2 * r.val + p'.val, by omega⟩ ⟨2 * s.val + q'.val, by omega⟩ *
              kaufmanRot2 bDual q' q := by
        intro q'
        rw [Matrix.mul_apply, ← Fintype.sum_equiv eIdx
          (fun tu : Fin n × Fin 2 ↦
            kaufmanRbRot n bDual ⟨2 * r.val + p.val, by omega⟩ (eIdx tu) *
              kaufmanRaRot n pos a (eIdx tu) ⟨2 * s.val + q'.val, by omega⟩)
          (fun j : Fin (2 * n) ↦
            kaufmanRbRot n bDual ⟨2 * r.val + p.val, by omega⟩ j *
              kaufmanRaRot n pos a j ⟨2 * s.val + q'.val, by omega⟩)
          (fun _ ↦ rfl)]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p' _ ↦ ?_
          simp [eIdx, kaufmanRbRot]
        · intro t _ htr
          refine Finset.sum_eq_zero fun p' _ ↦ ?_
          simp [eIdx, kaufmanRbRot, htr.symm]
        · intro habs; exact absurd (Finset.mem_univ r) habs
      exact Finset.sum_congr rfl fun q' _ ↦ hterm q'
    · intro t _ hts
      refine Finset.sum_eq_zero fun q' _ ↦ ?_
      simp [eIdx, kaufmanRbRot, hts]
    · intro habs; exact absurd (Finset.mem_univ s) habs
  rw [hmul]
  simp_rw [kaufmanRaRot_block hn pos a r s, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · by_cases hsr : s = r
      · subst hsr
        simp only [true_and, ↓reduceIte, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, kaufmanBlockA, Matrix.smul_apply, smul_eq_mul, ← rot2_mul_rot2 bDual p q,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p' _ ↦ by ring
      · simp [hsr]
    · by_cases hfn : s = finNext r
      · simp only [hfn, true_and, ↓reduceIte, Fin.sum_univ_two, Fin.reduceEq, and_false, false_and,
          and_self, mul_zero, zero_mul, zero_add, add_zero]
        by_cases hbd : r.val + 1 = n ∧ pos
        · simp only [hbd, and_self, ↓reduceIte, ← rot2_mul_e10_mul_rot2 a bDual p q]; ring
        · simp only [hbd, ↓reduceIte, rot2_mul_e10_mul_rot2 a bDual p q]
      · simp [hfn]
  · by_cases hfn : r = finNext s
    · simp only [hfn, true_and, ↓reduceIte, Fin.sum_univ_two, Fin.reduceEq, and_false, false_and,
        and_self, mul_zero, zero_mul, zero_add, add_zero]
      by_cases hbd : s.val + 1 = n ∧ pos
      · simp only [hbd, and_self, ↓reduceIte, ← rot2_mul_e01_mul_rot2 a bDual p q]; ring
      · simp only [hbd, ↓reduceIte, rot2_mul_e01_mul_rot2 a bDual p q]
    · simp [hfn]

/-- $2 \times 2$ Fourier momentum block $M(w) = A + e^{iw} B + e^{-iw} B^\dagger$. -/
noncomputable def kaufmanMk (a bDual w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  kaufmanBlockA a bDual + Complex.exp ((w : ℂ) * I) • kaufmanBlockB a bDual +
    Complex.exp (-((w : ℂ) * I)) • (kaufmanBlockB a bDual)ᴴ

/-- Diagonal entry $d(w) = \cosh(2a)\cosh(2\bar{b}) - \cos(w)\sinh(2a)\sinh(2\bar{b})$ of
`kaufmanMk a bDual w`. -/
noncomputable def kaufmanMkDiag (a bDual w : ℝ) : ℝ :=
  Real.cosh (2 * a) * Real.cosh (2 * bDual) - Real.cos w * Real.sinh (2 * a) * Real.sinh (2 * bDual)

/-- Definitional formula for `kaufmanMkDiag`. -/
theorem kaufmanMkDiag_def (a bDual w : ℝ) :
    kaufmanMkDiag a bDual w = Real.cosh (2 * a) * Real.cosh (2 * bDual) -
      Real.cos w * Real.sinh (2 * a) * Real.sinh (2 * bDual) := by rfl

/-- Upper off-diagonal entry
$o(w) = -\sin(w)\sinh(2a) + i(\cosh(2a)\sinh(2\bar{b}) - \cos(w)\sinh(2a)\cosh(2\bar{b}))$ of
`kaufmanMk a bDual w`. -/
noncomputable def kaufmanMkOffDiag (a bDual w : ℝ) : ℂ :=
  ((-Real.sin w * Real.sinh (2 * a) : ℝ) : ℂ) +
    I * ((Real.cosh (2 * a) * Real.sinh (2 * bDual) -
      Real.cos w * Real.sinh (2 * a) * Real.cosh (2 * bDual) : ℝ) : ℂ)

/-- Explicit entries of `kaufmanMk a bDual w`: diagonal `kaufmanMkDiag` and Hermitian off-diagonal
`kaufmanMkOffDiag`. -/
theorem kaufmanMk_entries (a bDual w : ℝ) :
    kaufmanMk a bDual w 0 0 = (kaufmanMkDiag a bDual w : ℂ) ∧
    kaufmanMk a bDual w 1 1 = (kaufmanMkDiag a bDual w : ℂ) ∧
    kaufmanMk a bDual w 0 1 = kaufmanMkOffDiag a bDual w ∧
    kaufmanMk a bDual w 1 0 = star (kaufmanMkOffDiag a bDual w) := by
  have he_pos : Complex.exp ((w : ℂ) * I) = (Real.cos w : ℂ) + (Real.sin w : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he_neg : Complex.exp (-((w : ℂ) * I)) = (Real.cos w : ℂ) - (Real.sin w : ℂ) * I := by
    rw [show -((w : ℂ) * I) = ((-w : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hcsC : (Real.cosh bDual : ℂ) ^ 2 - (Real.sinh bDual : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq bDual
  have hch2C : (Real.cosh (2 * bDual) : ℂ) =
      (Real.cosh bDual : ℂ) ^ 2 + (Real.sinh bDual : ℂ) ^ 2 := by
    exact_mod_cast (by linarith [Real.cosh_two_mul bDual, Real.cosh_sq_sub_sinh_sq bDual] :
      Real.cosh (2 * bDual) = Real.cosh bDual ^ 2 + Real.sinh bDual ^ 2)
  have hI : I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [kaufmanMk, kaufmanBlockA, kaufmanBlockB, kaufmanRot2, kaufmanMkDiag,
      Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, smul_eq_mul, he_pos, he_neg, Complex.star_def, map_mul, map_neg,
      map_div₀, map_ofNat, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  · simp only [kaufmanMk, kaufmanBlockA, kaufmanBlockB, kaufmanRot2, kaufmanMkDiag,
      Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, he_pos, he_neg, Complex.star_def,
      map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  · simp only [kaufmanMk, kaufmanBlockA, kaufmanBlockB, kaufmanRot2, kaufmanMkOffDiag,
      Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      he_pos, he_neg, Complex.star_def, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, hch2C]
    linear_combination (Real.sin w : ℂ) * (Real.sinh (2 * a) : ℂ) *
      ((Real.cosh bDual : ℂ) ^ 2 - (Real.sinh bDual : ℂ) ^ 2) * hI -
      (Real.sin w : ℂ) * (Real.sinh (2 * a) : ℂ) * hcsC
  · simp only [kaufmanMk, kaufmanBlockA, kaufmanBlockB, kaufmanRot2, kaufmanMkOffDiag,
      Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      he_pos, he_neg, Complex.star_def, map_add, map_sub, map_mul, map_neg, map_pow,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow, hch2C]
    linear_combination (Real.sin w : ℂ) * (Real.sinh (2 * a) : ℂ) *
      ((Real.cosh bDual : ℂ) ^ 2 - (Real.sinh bDual : ℂ) ^ 2) * hI -
      (Real.sin w : ℂ) * (Real.sinh (2 * a) : ℂ) * hcsC

/-- **Unit determinant of the $2 \times 2$ momentum block**: $\det M_k = 1$. -/
theorem det_kaufmanMk (a bDual w : ℝ) : (kaufmanMk a bDual w).det = 1 := by
  rcases kaufmanMk_entries a bDual w with ⟨h00, h11, h01, h10⟩
  rw [Matrix.det_fin_two, h00, h11, h01, h10]
  simp only [kaufmanMkDiag, kaufmanMkOffDiag, Complex.star_def, map_add, map_sub, map_mul,
    map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_neg]
  have ha : (Real.cosh (2 * a) : ℂ) ^ 2 - (Real.sinh (2 * a) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (2 * a)
  have hb : (Real.cosh (2 * bDual) : ℂ) ^ 2 - (Real.sinh (2 * bDual) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (2 * bDual)
  have hw : (Real.cos w : ℂ) ^ 2 + (Real.sin w : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq w
  have hI : I ^ 2 = -1 := Complex.I_sq
  linear_combination
    (Real.cosh (2 * a) : ℂ) ^ 2 * hb -
    (Real.cos w : ℂ) ^ 2 * (Real.sinh (2 * a) : ℂ) ^ 2 * hb -
    (Real.sinh (2 * a) : ℂ) ^ 2 * hw + ha +
    ((Real.cosh (2 * a) : ℂ) * (Real.sinh (2 * bDual) : ℂ) -
      (Real.cos w : ℂ) * (Real.sinh (2 * a) : ℂ) * (Real.cosh (2 * bDual) : ℂ)) ^ 2 * hI

/-- Trace of the $2 \times 2$ momentum block: $\mathrm{Tr}(M_k) = 2 d_k$. -/
theorem trace_kaufmanMk (a bDual w : ℝ) :
    (kaufmanMk a bDual w).trace =
      2 * ((Real.cosh (2 * a) * Real.cosh (2 * bDual) -
        Real.cos w * Real.sinh (2 * a) * Real.sinh (2 * bDual) : ℝ) : ℂ) := by
  rcases kaufmanMk_entries a bDual w with ⟨h00, h11, _, _⟩
  rw [Matrix.trace_fin_two, h00, h11, kaufmanMkDiag]; ring

/-! ### 3. Hyperbolic Triangle Angles & Explicit Bloch Eigenvectors (L4459–4536) -/

/-- Lower bound $d(w) \ge 1$ for all real $(a, \bar{b}, w)$. -/
theorem one_le_kaufmanMkDiag (a bDual w : ℝ) : 1 ≤ kaufmanMkDiag a bDual w := by
  have hsq : kaufmanMkDiag a bDual w ^ 2 =
      1 + (-Real.sin w * Real.sinh (2 * a)) ^ 2 +
        (Real.cosh (2 * a) * Real.sinh (2 * bDual) -
          Real.cos w * Real.sinh (2 * a) * Real.cosh (2 * bDual)) ^ 2 := by
    unfold kaufmanMkDiag
    have ha := Real.cosh_sq_sub_sinh_sq (2 * a)
    have hb := Real.cosh_sq_sub_sinh_sq (2 * bDual)
    have hw := Real.cos_sq_add_sin_sq w
    linear_combination
      Real.cosh (2 * a) ^ 2 * hb - Real.cos w ^ 2 * Real.sinh (2 * a) ^ 2 * hb -
      Real.sinh (2 * a) ^ 2 * hw + ha
  have hpos : 0 < kaufmanMkDiag a bDual w := by
    unfold kaufmanMkDiag
    have hca : |Real.sinh (2 * a)| < Real.cosh (2 * a) := by
      rw [abs_lt]
      have h1 := Real.cosh_pos (2 * a)
      have h2 := Real.cosh_sq_sub_sinh_sq (2 * a)
      constructor <;> nlinarith
    have hcb : |Real.sinh (2 * bDual)| < Real.cosh (2 * bDual) := by
      rw [abs_lt]
      have h1 := Real.cosh_pos (2 * bDual)
      have h2 := Real.cosh_sq_sub_sinh_sq (2 * bDual)
      constructor <;> nlinarith
    have hprod : |Real.cos w * Real.sinh (2 * a) * Real.sinh (2 * bDual)| ≤
        |Real.sinh (2 * a)| * |Real.sinh (2 * bDual)| := by
      rw [abs_mul, abs_mul]
      calc |Real.cos w| * |Real.sinh (2 * a)| * |Real.sinh (2 * bDual)| ≤
            1 * |Real.sinh (2 * a)| * |Real.sinh (2 * bDual)| := by
              gcongr; exact Real.abs_cos_le_one w
        _ = |Real.sinh (2 * a)| * |Real.sinh (2 * bDual)| := by ring
    have hlt : |Real.sinh (2 * a)| * |Real.sinh (2 * bDual)| <
        Real.cosh (2 * a) * Real.cosh (2 * bDual) :=
      mul_lt_mul'' hca hcb (abs_nonneg _) (abs_nonneg _)
    linarith [(abs_le.mp hprod).2]
  nlinarith [sq_nonneg (-Real.sin w * Real.sinh (2 * a)),
    sq_nonneg (Real.cosh (2 * a) * Real.sinh (2 * bDual) -
      Real.cos w * Real.sinh (2 * a) * Real.cosh (2 * bDual))]

/-- Nonnegative Onsager–Kaufman hyperbolic triangle side $\gamma(w) \ge 0$ satisfying
$\cosh \gamma(w) = \cosh(2a)\cosh(2\bar{b}) - \cos(w)\sinh(2a)\sinh(2\bar{b})$. -/
noncomputable def kaufmanGammaAngle (a bDual w : ℝ) : ℝ :=
  Real.arcosh (kaufmanMkDiag a bDual w)

/-- Definitional formula for `kaufmanGammaAngle`. -/
theorem kaufmanGammaAngle_def (a bDual w : ℝ) :
    kaufmanGammaAngle a bDual w = Real.arcosh (kaufmanMkDiag a bDual w) := by rfl

/-- Hyperbolic triangle angle $\delta(w) = \arg(i \, o(w)) \in (-\pi, \pi]$. -/
noncomputable def kaufmanDelta (a bDual w : ℝ) : ℝ :=
  (I * kaufmanMkOffDiag a bDual w).arg

/-- Hyperbolic law of cosines for `kaufmanGammaAngle`. -/
theorem cosh_kaufmanGammaAngle (a bDual w : ℝ) :
    Real.cosh (kaufmanGammaAngle a bDual w) =
      Real.cosh (2 * a) * Real.cosh (2 * bDual) -
        Real.cos w * Real.sinh (2 * a) * Real.sinh (2 * bDual) :=
  Real.cosh_arcosh (one_le_kaufmanMkDiag a bDual w)

/-- Nonnegativity $\gamma(w) \ge 0$ of `kaufmanGammaAngle`. -/
theorem kaufmanGammaAngle_nonneg (a bDual w : ℝ) : 0 ≤ kaufmanGammaAngle a bDual w :=
  Real.arcosh_nonneg (one_le_kaufmanMkDiag a bDual w)

private lemma norm_I_mul_kaufmanMkOffDiag (a bDual w : ℝ) :
    ‖I * kaufmanMkOffDiag a bDual w‖ = Real.sinh (kaufmanGammaAngle a bDual w) := by
  have hge : 1 ≤ kaufmanMkDiag a bDual w := one_le_kaufmanMkDiag a bDual w
  rw [kaufmanGammaAngle, Real.sinh_arcosh hge]
  have hsq : ‖I * kaufmanMkOffDiag a bDual w‖ ^ 2 = kaufmanMkDiag a bDual w ^ 2 - 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.sq_norm, Complex.normSq_apply]
    simp only [kaufmanMkOffDiag, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, one_mul, zero_add]
    unfold kaufmanMkDiag
    have ha := Real.cosh_sq_sub_sinh_sq (2 * a)
    have hb := Real.cosh_sq_sub_sinh_sq (2 * bDual)
    have hw := Real.cos_sq_add_sin_sq w
    linear_combination
      -(Real.cosh (2 * a) ^ 2 * hb) + Real.cos w ^ 2 * Real.sinh (2 * a) ^ 2 * hb +
      Real.sinh (2 * a) ^ 2 * hw - ha
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Hyperbolic triangle cosine identity:
$\sinh\gamma(w)\cos\delta(w) = \cos(w)\sinh(2a)\cosh(2\bar{b}) - \cosh(2a)\sinh(2\bar{b})$. -/
theorem sinh_kaufmanGammaAngle_mul_cos_delta (a bDual w : ℝ) :
    Real.sinh (kaufmanGammaAngle a bDual w) * Real.cos (kaufmanDelta a bDual w) =
      Real.cos w * Real.sinh (2 * a) * Real.cosh (2 * bDual) -
        Real.cosh (2 * a) * Real.sinh (2 * bDual) := by
  rw [← norm_I_mul_kaufmanMkOffDiag, kaufmanDelta, Complex.norm_mul_cos_arg]
  simp only [kaufmanMkOffDiag, mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul, Complex.add_re,
    Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re, Complex.ofReal_re, zero_add]
  ring

/-- Hyperbolic triangle sine identity:
$\sinh\gamma(w)\sin\delta(w) = -\sin(w)\sinh(2a)$. -/
theorem sinh_kaufmanGammaAngle_mul_sin_delta (a bDual w : ℝ) :
    Real.sinh (kaufmanGammaAngle a bDual w) * Real.sin (kaufmanDelta a bDual w) =
      -Real.sin w * Real.sinh (2 * a) := by
  rw [← norm_I_mul_kaufmanMkOffDiag, kaufmanDelta, Complex.norm_mul_sin_arg]
  simp only [kaufmanMkOffDiag, mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul, Complex.add_im,
    Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re, one_mul, zero_add,
    Complex.neg_im, Complex.ofReal_im, neg_zero, add_zero]

/-- Hyperbolic normal form of `kaufmanMk`:
$M(w) = \cosh\gamma \cdot I_2 + i \sinh\gamma \begin{pmatrix} 0 & -e^{i\delta} \\ e^{-i\delta} & 0
\end{pmatrix}$. -/
theorem kaufmanMk_eq_hyperbolic (a bDual w γ δ : ℝ)
    (hcosh : Real.cosh γ = kaufmanMkDiag a bDual w)
    (hcos : Real.sinh γ * Real.cos δ =
      Real.cos w * Real.sinh (2 * a) * Real.cosh (2 * bDual) -
        Real.cosh (2 * a) * Real.sinh (2 * bDual))
    (hsin : Real.sinh γ * Real.sin δ = -Real.sin w * Real.sinh (2 * a)) :
    kaufmanMk a bDual w =
      !![(Real.cosh γ : ℂ),
         -I * (Real.sinh γ : ℂ) * Complex.exp ((δ : ℂ) * I);
         I * (Real.sinh γ : ℂ) * Complex.exp (-((δ : ℂ) * I)),
         (Real.cosh γ : ℂ)] := by
  rcases kaufmanMk_entries a bDual w with ⟨h00, h11, h01, h10⟩
  have he_pos : Complex.exp ((δ : ℂ) * I) = (Real.cos δ : ℂ) + (Real.sin δ : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he_neg : Complex.exp (-((δ : ℂ) * I)) = (Real.cos δ : ℂ) - (Real.sin δ : ℂ) * I := by
    rw [show -((δ : ℂ) * I) = ((-δ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hcosC : (Real.sinh γ : ℂ) * (Real.cos δ : ℂ) =
      ((Real.cos w * Real.sinh (2 * a) * Real.cosh (2 * bDual) -
        Real.cosh (2 * a) * Real.sinh (2 * bDual) : ℝ) : ℂ) := by exact_mod_cast hcos
  have hsinC : (Real.sinh γ : ℂ) * (Real.sin δ : ℂ) =
      ((-Real.sin w * Real.sinh (2 * a) : ℝ) : ℂ) := by exact_mod_cast hsin
  ext p q
  fin_cases p <;> fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp [h00, hcosh]
  · simp only [h01, kaufmanMkOffDiag, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, he_pos]
    have hI : I * I = -1 := Complex.I_mul_I
    calc _ = (Real.sinh γ : ℂ) * (Real.sin δ : ℂ) -
            I * ((Real.sinh γ : ℂ) * (Real.cos δ : ℂ)) := by
          rw [hcosC, hsinC, Complex.ofReal_sub, Complex.ofReal_sub]; ring
      _ = -I * (Real.sinh γ : ℂ) * ((Real.cos δ : ℂ) + (Real.sin δ : ℂ) * I) := by
          linear_combination (Real.sinh γ : ℂ) * (Real.sin δ : ℂ) * hI
  · simp only [h10, kaufmanMkOffDiag, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.star_def, map_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal, he_neg]
    have hI : I * I = -1 := Complex.I_mul_I
    calc _ = (Real.sinh γ : ℂ) * (Real.sin δ : ℂ) +
            I * ((Real.sinh γ : ℂ) * (Real.cos δ : ℂ)) := by
          rw [hcosC, hsinC, Complex.ofReal_sub, Complex.ofReal_sub]; ring
      _ = I * (Real.sinh γ : ℂ) * ((Real.cos δ : ℂ) - (Real.sin δ : ℂ) * I) := by
          linear_combination (Real.sinh γ : ℂ) * (Real.sin δ : ℂ) * hI
  · simp [h11, hcosh]

/-- Upper $2$-component eigenvector $u^\uparrow(\delta) = \frac{1}{\sqrt{2}}
\begin{pmatrix} e^{i\delta/2} \\ i e^{-i\delta/2} \end{pmatrix}$ of $M(w)$ for eigenvalue
$e^{+\gamma}$. -/
noncomputable def kaufmanUkUpVec (δ : ℝ) : Fin 2 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℝ) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I),
    ((Real.sqrt 2)⁻¹ : ℝ) * I * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))]

/-- Definitional formula for `kaufmanUkUpVec`. -/
theorem kaufmanUkUpVec_def (δ : ℝ) : kaufmanUkUpVec δ =
    ![((Real.sqrt 2)⁻¹ : ℝ) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I),
      ((Real.sqrt 2)⁻¹ : ℝ) * I * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))] := by rfl

/-- Lower $2$-component eigenvector $u^\downarrow(\delta) = \frac{1}{\sqrt{2}}
\begin{pmatrix} i e^{i\delta/2} \\ e^{-i\delta/2} \end{pmatrix}$ of $M(w)$ for eigenvalue
$e^{-\gamma}$. -/
noncomputable def kaufmanUkDownVec (δ : ℝ) : Fin 2 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℝ) * I * Complex.exp (((δ / 2 : ℝ) : ℂ) * I),
    ((Real.sqrt 2)⁻¹ : ℝ) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))]

/-- Definitional formula for `kaufmanUkDownVec`. -/
theorem kaufmanUkDownVec_def (δ : ℝ) : kaufmanUkDownVec δ =
    ![((Real.sqrt 2)⁻¹ : ℝ) * I * Complex.exp (((δ / 2 : ℝ) : ℂ) * I),
      ((Real.sqrt 2)⁻¹ : ℝ) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))] := by rfl

/-- Upper eigenvector $u_k^\uparrow$ of `kaufmanMk a bDual w`. -/
noncomputable def kaufmanUkUp (a bDual w : ℝ) : Fin 2 → ℂ :=
  kaufmanUkUpVec (kaufmanDelta a bDual w)

/-- Lower eigenvector $u_k^\downarrow$ of `kaufmanMk a bDual w`. -/
noncomputable def kaufmanUkDown (a bDual w : ℝ) : Fin 2 → ℂ :=
  kaufmanUkDownVec (kaufmanDelta a bDual w)

/-- Parametric eigenvector equation $M(w) u^\uparrow(\delta) = e^{+\gamma} u^\uparrow(\delta)$
valid for any signed hyperbolic pair $(\gamma, \delta)$. -/
theorem kaufmanMk_mulVec_ukUpVec (a bDual w γ δ : ℝ)
    (hcosh : Real.cosh γ = kaufmanMkDiag a bDual w)
    (hcos : Real.sinh γ * Real.cos δ =
      Real.cos w * Real.sinh (2 * a) * Real.cosh (2 * bDual) -
        Real.cosh (2 * a) * Real.sinh (2 * bDual))
    (hsin : Real.sinh γ * Real.sin δ = -Real.sin w * Real.sinh (2 * a)) :
    kaufmanMk a bDual w *ᵥ kaufmanUkUpVec δ = (Real.exp γ : ℂ) • kaufmanUkUpVec δ := by
  rw [kaufmanMk_eq_hyperbolic a bDual w γ δ hcosh hcos hsin]
  have h1 : Complex.exp ((δ : ℂ) * I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) =
      Complex.exp (((δ / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (-((δ : ℂ) * I)) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I) =
      Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp : (Real.exp γ : ℂ) = (Real.cosh γ : ℂ) + (Real.sinh γ : ℂ) := by
    exact_mod_cast (Real.cosh_add_sinh γ).symm
  ext p
  fin_cases p <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      kaufmanUkUpVec, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hexp]
  · calc _ = ((Real.sqrt 2)⁻¹ : ℝ) * (Real.cosh γ : ℂ) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I) +
          (-(I * I)) * ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sinh γ : ℂ) *
            (Complex.exp ((δ : ℂ) * I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))) := by ring
      _ = _ := by rw [Complex.I_mul_I, h1]; ring
  · calc _ = ((Real.sqrt 2)⁻¹ : ℝ) * I * (Real.sinh γ : ℂ) *
            (Complex.exp (-((δ : ℂ) * I)) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I)) +
          ((Real.sqrt 2)⁻¹ : ℝ) * I * (Real.cosh γ : ℂ) *
            Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) := by ring
      _ = _ := by rw [h2]; ring

/-- Parametric eigenvector equation
$M(w) u^\downarrow(\delta) = e^{-\gamma} u^\downarrow(\delta)$. -/
theorem kaufmanMk_mulVec_ukDownVec (a bDual w γ δ : ℝ)
    (hcosh : Real.cosh γ = kaufmanMkDiag a bDual w)
    (hcos : Real.sinh γ * Real.cos δ =
      Real.cos w * Real.sinh (2 * a) * Real.cosh (2 * bDual) -
        Real.cosh (2 * a) * Real.sinh (2 * bDual))
    (hsin : Real.sinh γ * Real.sin δ = -Real.sin w * Real.sinh (2 * a)) :
    kaufmanMk a bDual w *ᵥ kaufmanUkDownVec δ = (Real.exp (-γ) : ℂ) • kaufmanUkDownVec δ := by
  rw [kaufmanMk_eq_hyperbolic a bDual w γ δ hcosh hcos hsin]
  have h1 : Complex.exp ((δ : ℂ) * I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) =
      Complex.exp (((δ / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (-((δ : ℂ) * I)) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I) =
      Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp : (Real.exp (-γ) : ℂ) = (Real.cosh γ : ℂ) - (Real.sinh γ : ℂ) := by
    exact_mod_cast (Real.cosh_sub_sinh γ).symm
  ext p
  fin_cases p <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      kaufmanUkDownVec, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hexp]
  · calc _ = ((Real.sqrt 2)⁻¹ : ℝ) * I * (Real.cosh γ : ℂ) *
            Complex.exp (((δ / 2 : ℝ) : ℂ) * I) -
          ((Real.sqrt 2)⁻¹ : ℝ) * I * (Real.sinh γ : ℂ) *
            (Complex.exp ((δ : ℂ) * I) * Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I))) := by ring
      _ = _ := by rw [h1]; ring
  · calc _ = (I * I) * ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sinh γ : ℂ) *
            (Complex.exp (-((δ : ℂ) * I)) * Complex.exp (((δ / 2 : ℝ) : ℂ) * I)) +
          ((Real.sqrt 2)⁻¹ : ℝ) * (Real.cosh γ : ℂ) *
            Complex.exp (-(((δ / 2 : ℝ) : ℂ) * I)) := by ring
      _ = _ := by rw [Complex.I_mul_I, h2]; ring

/-- Eigenvector equation $M(w) u_k^\uparrow = e^{+\gamma(w)} u_k^\uparrow$. -/
theorem kaufmanMk_mulVec_ukUp (a bDual w : ℝ) :
    kaufmanMk a bDual w *ᵥ kaufmanUkUp a bDual w =
      (Real.exp (kaufmanGammaAngle a bDual w) : ℂ) • kaufmanUkUp a bDual w :=
  kaufmanMk_mulVec_ukUpVec a bDual w _ _ (cosh_kaufmanGammaAngle a bDual w)
    (sinh_kaufmanGammaAngle_mul_cos_delta a bDual w)
    (sinh_kaufmanGammaAngle_mul_sin_delta a bDual w)

/-- Eigenvector equation $M(w) u_k^\downarrow = e^{-\gamma(w)} u_k^\downarrow$. -/
theorem kaufmanMk_mulVec_ukDown (a bDual w : ℝ) :
    kaufmanMk a bDual w *ᵥ kaufmanUkDown a bDual w =
      (Real.exp (-kaufmanGammaAngle a bDual w) : ℂ) • kaufmanUkDown a bDual w :=
  kaufmanMk_mulVec_ukDownVec a bDual w _ _ (cosh_kaufmanGammaAngle a bDual w)
    (sinh_kaufmanGammaAngle_mul_cos_delta a bDual w)
    (sinh_kaufmanGammaAngle_mul_sin_delta a bDual w)

/-- Plane-wave $2n$-component Bloch vector $\phi(w, u)$ with block $s$ equal to
$\frac{1}{\sqrt{n}} e^{i s w} u$. -/
noncomputable def kaufmanBlochVec (n : ℕ) (w : ℝ) (u : Fin 2 → ℂ) : Fin (2 * n) → ℂ :=
  fun k ↦ (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp ((((k.val / 2 : ℕ) : ℝ) * w : ℝ) * I) *
    u ⟨k.val % 2, Nat.mod_lt _ two_pos⟩

/-- Definitional formula for `kaufmanBlochVec`. -/
theorem kaufmanBlochVec_def (n : ℕ) (w : ℝ) (u : Fin 2 → ℂ) (k : Fin (2 * n)) :
    kaufmanBlochVec n w u k = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
      Complex.exp ((((k.val / 2 : ℕ) : ℝ) * w : ℝ) * I) *
        u ⟨k.val % 2, Nat.mod_lt _ two_pos⟩ := by rfl

/-- Coordinate evaluation of `kaufmanBlochVec` on block $(t, v)$. -/
@[simp]
theorem kaufmanBlochVec_block (n : ℕ) (w : ℝ) (u : Fin 2 → ℂ) (t : Fin n) (v : Fin 2) :
    kaufmanBlochVec n w u ⟨2 * t.val + v.val, by omega⟩ =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (((t.val : ℝ) * w : ℝ) * I) * u v := by
  have hd : (2 * t.val + v.val) / 2 = t.val := by omega
  have hm : (2 * t.val + v.val) % 2 = v.val := by omega
  simp [kaufmanBlochVec, hd, hm]

/-- Upper eigenvector $\phi_k^\uparrow$ of $V_0^\pm$ for momentum $w_k = \pi k / n$. -/
noncomputable def kaufmanPhiUp (n : ℕ) (a bDual w : ℝ) : Fin (2 * n) → ℂ :=
  kaufmanBlochVec n w (kaufmanUkUp a bDual w)

/-- Lower eigenvector $\phi_k^\downarrow$ of $V_0^\pm$ for momentum $w_k = \pi k / n$. -/
noncomputable def kaufmanPhiDown (n : ℕ) (a bDual w : ℝ) : Fin (2 * n) → ℂ :=
  kaufmanBlochVec n w (kaufmanUkDown a bDual w)

/-- **Block-circulant eigenvector lifting theorem**: if $e^{i n w} = \mp 1$ (`-1` for `pos = true`,
`+1` for `pos = false`) and $M(w) u = \lambda u$, then $V_0^\pm \phi(w, u) = \lambda \phi(w, u)$. -/
theorem kaufmanV0Rot_mulVec_blochVec {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (a bDual w : ℝ)
    (u : Fin 2 → ℂ) (lam : ℂ)
    (hbc : Complex.exp (((n : ℝ) * w : ℝ) * I) = if pos then -1 else 1)
    (heig : kaufmanMk a bDual w *ᵥ u = lam • u) :
    kaufmanV0Rot n pos a bDual *ᵥ kaufmanBlochVec n w u = lam • kaufmanBlochVec n w u := by
  let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun ⟨t, v⟩ ↦ ⟨2 * t.val + v.val, by omega⟩
      invFun := fun k ↦ (⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ two_pos⟩)
      left_inv := fun ⟨t, v⟩ ↦ by ext <;> dsimp only <;> omega
      right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
  ext k
  obtain ⟨⟨r, p⟩, rfl⟩ := eIdx.surjective k
  dsimp only [eIdx, Equiv.coe_fn_mk]
  rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv eIdx
    (fun sv : Fin n × Fin 2 ↦
      kaufmanV0Rot n pos a bDual ⟨2 * r.val + p.val, by omega⟩ (eIdx sv) *
        kaufmanBlochVec n w u (eIdx sv))
    (fun j : Fin (2 * n) ↦
      kaufmanV0Rot n pos a bDual ⟨2 * r.val + p.val, by omega⟩ j * kaufmanBlochVec n w u j)
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp only [eIdx, Equiv.coe_fn_mk, kaufmanBlochVec_block, kaufmanV0Rot_block hn pos a bDual r]
  have hsplit : ∀ s : Fin n,
      (∑ q : Fin 2,
        ((if s = r then kaufmanBlockA a bDual p q else 0) +
          (if s = finNext r then
            if r.val + 1 = n ∧ pos then -kaufmanBlockB a bDual p q
            else kaufmanBlockB a bDual p q else 0) +
          (if r = finNext s then
            if s.val + 1 = n ∧ pos then -(kaufmanBlockB a bDual)ᴴ p q
            else (kaufmanBlockB a bDual)ᴴ p q else 0)) *
        ((((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (((s.val : ℝ) * w : ℝ) * I) * u q)) =
      (if s = r then
        (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (((r.val : ℝ) * w : ℝ) * I) *
          ∑ q : Fin 2, kaufmanBlockA a bDual p q * u q else 0) +
      (if s = finNext r then
        (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (((r.val : ℝ) * w : ℝ) * I) *
          (Complex.exp ((w : ℂ) * I) * ∑ q : Fin 2, kaufmanBlockB a bDual p q * u q) else 0) +
      (if r = finNext s then
        (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (((r.val : ℝ) * w : ℝ) * I) *
          (Complex.exp (-((w : ℂ) * I)) *
            ∑ q : Fin 2, (kaufmanBlockB a bDual)ᴴ p q * u q) else 0) := by
    intro s
    have hnext_exp : s = finNext r →
        (if r.val + 1 = n ∧ pos then (-1 : ℂ) else 1) *
          Complex.exp (((s.val : ℝ) * w : ℝ) * I) =
        Complex.exp (((r.val : ℝ) * w : ℝ) * I) * Complex.exp ((w : ℂ) * I) := by
      rintro rfl
      by_cases hlt : r.val + 1 < n
      · have hne : r.val + 1 ≠ n := by omega
        have hval : (finNext r).val = r.val + 1 := by simp [finNext_val, Nat.mod_eq_of_lt hlt]
        simp only [hne, false_and, ↓reduceIte, one_mul, hval, ← Complex.exp_add]
        congr 1; push_cast; ring
      · have hlast : r.val + 1 = n := by omega
        have hval : (finNext r).val = 0 := by simp [finNext_val, hlast]
        have hrew : ((r.val : ℝ) * w : ℝ) * I + (w : ℂ) * I = ((n : ℝ) * w : ℝ) * I := by
          have hnC : (r.val : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hlast
          push_cast; linear_combination (w : ℂ) * I * hnC
        rw [← Complex.exp_add, hrew, hbc, hval]
        cases pos <;> simp [hlast]
    have hprev_exp : r = finNext s →
        (if s.val + 1 = n ∧ pos then (-1 : ℂ) else 1) *
          Complex.exp (((s.val : ℝ) * w : ℝ) * I) =
        Complex.exp (((r.val : ℝ) * w : ℝ) * I) * Complex.exp (-((w : ℂ) * I)) := by
      intro hfn
      have hv := congrArg Fin.val hfn; simp only [finNext_val] at hv
      by_cases hlt : s.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv
        have hne : s.val + 1 ≠ n := by omega
        simp only [hne, false_and, ↓reduceIte, one_mul, ← Complex.exp_add]
        congr 1
        have hrC : (r.val : ℂ) = (s.val : ℂ) + 1 := by exact_mod_cast hv
        push_cast; linear_combination -(w : ℂ) * I * hrC
      · have hlast : s.val + 1 = n := by omega
        rw [hlast, Nat.mod_self] at hv
        have hrew : ((s.val : ℝ) * w : ℝ) * I = ((n : ℝ) * w : ℝ) * I - (w : ℂ) * I := by
          have hnC : (s.val : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hlast
          push_cast; linear_combination (w : ℂ) * I * hnC
        rw [hrew, sub_eq_add_neg, Complex.exp_add, hbc, hv]
        cases pos <;> simp [hlast]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · by_cases hsr : s = r
        · subst hsr; simp only [↓reduceIte, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
        · simp [hsr]
      · by_cases hfn : s = finNext r
        · have heq := hnext_exp hfn
          simp only [hfn, ↓reduceIte]
          calc ∑ q : Fin 2,
                (if r.val + 1 = n ∧ pos then -kaufmanBlockB a bDual p q
                  else kaufmanBlockB a bDual p q) *
                ((((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
                  Complex.exp ((((finNext r).val : ℝ) * w : ℝ) * I) * u q) =
              (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
                ((if r.val + 1 = n ∧ pos then (-1 : ℂ) else 1) *
                  Complex.exp ((((finNext r).val : ℝ) * w : ℝ) * I)) *
                ∑ q : Fin 2, kaufmanBlockB a bDual p q * u q := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                by_cases hbd : r.val + 1 = n ∧ pos <;> simp [hbd] <;> ring
            _ = _ := by rw [← hfn, heq]; ring
        · simp [hfn]
    · by_cases hfn : r = finNext s
      · have heq := hprev_exp hfn
        simp only [hfn, ↓reduceIte]
        calc ∑ q : Fin 2,
              (if s.val + 1 = n ∧ pos then -(kaufmanBlockB a bDual)ᴴ p q
                else (kaufmanBlockB a bDual)ᴴ p q) *
              ((((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (((s.val : ℝ) * w : ℝ) * I) * u q) =
            (((Real.sqrt n)⁻¹ : ℝ) : ℂ) *
              ((if s.val + 1 = n ∧ pos then (-1 : ℂ) else 1) *
                Complex.exp (((s.val : ℝ) * w : ℝ) * I)) *
              ∑ q : Fin 2, (kaufmanBlockB a bDual)ᴴ p q * u q := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              by_cases hbd : s.val + 1 = n ∧ pos <;> simp [hbd] <;> ring
          _ = _ := by rw [heq, hfn]; ring
      · simp [hfn]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ s : Fin n, if s = r then
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (((r.val : ℝ) * w : ℝ) * I) *
        ∑ q : Fin 2, kaufmanBlockA a bDual p q * u q else 0) =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (((r.val : ℝ) * w : ℝ) * I) *
        ∑ q : Fin 2, kaufmanBlockA a bDual p q * u q := by simp
  have h2 : (∑ s : Fin n, if s = finNext r then
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (((r.val : ℝ) * w : ℝ) * I) *
        (Complex.exp ((w : ℂ) * I) * ∑ q : Fin 2, kaufmanBlockB a bDual p q * u q) else 0) =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (((r.val : ℝ) * w : ℝ) * I) *
        (Complex.exp ((w : ℂ) * I) * ∑ q : Fin 2, kaufmanBlockB a bDual p q * u q) := by simp
  let prevR : Fin n := ⟨(r.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hprev_iff : ∀ s : Fin n, r = finNext s ↔ s = prevR := by
    intro s
    have hprev_next : finNext prevR = r := by
      refine Fin.ext ?_; simp only [finNext_val, prevR]
      by_cases hr0 : r.val = 0
      · have h0 : (0 + n - 1) % n = n - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hr0, h0, show n - 1 + 1 = n by omega, Nat.mod_self]
      · have h0 : (r.val + n - 1) % n = r.val - 1 := by
          rw [show r.val + n - 1 = (r.val - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h0, show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt r.isLt]
    exact ⟨fun h ↦ (finNext_bijective n).1 (h.symm.trans hprev_next.symm),
      fun h ↦ h ▸ hprev_next.symm⟩
  have h3 : (∑ s : Fin n, if r = finNext s then
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (((r.val : ℝ) * w : ℝ) * I) *
        (Complex.exp (-((w : ℂ) * I)) *
          ∑ q : Fin 2, (kaufmanBlockB a bDual)ᴴ p q * u q) else 0) =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (((r.val : ℝ) * w : ℝ) * I) *
        (Complex.exp (-((w : ℂ) * I)) *
          ∑ q : Fin 2, (kaufmanBlockB a bDual)ᴴ p q * u q) := by
    simp_rw [hprev_iff]; simp
  rw [h1, h2, h3]
  have heig_p := congrFun heig p
  simp only [Matrix.mulVec, dotProduct, kaufmanMk, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    Pi.smul_apply] at heig_p
  simp only [Pi.smul_apply, smul_eq_mul, kaufmanBlochVec_block]
  linear_combination (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * Complex.exp (((r.val : ℝ) * w : ℝ) * I) * heig_p

private lemma exp_mode_bc {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (k : ℕ)
    (hk : (k % 2 = 1) ↔ pos = true) :
    Complex.exp (((n : ℝ) * ((k : ℝ) * Real.pi / n) : ℝ) * I) = if pos then -1 else 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ((n : ℝ) * ((k : ℝ) * Real.pi / n) : ℝ) * I = (k : ℂ) * (Real.pi * I) by
    rw [mul_div_cancel₀ _ hn0]; push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  cases pos
  · have : k % 2 ≠ 1 := by simpa using hk.not.mpr (by decide)
    simpa using (Nat.even_iff.mpr (by omega) : Even k).neg_one_pow
  · simpa using (Nat.odd_iff.mpr (hk.mpr rfl) : Odd k).neg_one_pow

/-- Sector eigenvector equation $V_0^\pm \phi_k^\uparrow = e^{+\gamma(w_k)} \phi_k^\uparrow$ for
$w_k = \pi k / n$ with $k$ odd (`pos = true`) or even (`pos = false`). -/
theorem kaufmanV0Rot_mulVec_phiUp {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (a bDual : ℝ) (k : ℕ)
    (hk : (k % 2 = 1) ↔ pos = true) :
    kaufmanV0Rot n pos a bDual *ᵥ kaufmanPhiUp n a bDual ((k : ℝ) * Real.pi / n) =
      (Real.exp (kaufmanGammaAngle a bDual ((k : ℝ) * Real.pi / n)) : ℂ) •
        kaufmanPhiUp n a bDual ((k : ℝ) * Real.pi / n) :=
  kaufmanV0Rot_mulVec_blochVec hn pos a bDual _ _ _ (exp_mode_bc hn pos k hk)
    (kaufmanMk_mulVec_ukUp _ _ _)

/-- Sector eigenvector equation $V_0^\pm \phi_k^\downarrow = e^{-\gamma(w_k)} \phi_k^\downarrow$. -/
theorem kaufmanV0Rot_mulVec_phiDown {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (a bDual : ℝ) (k : ℕ)
    (hk : (k % 2 = 1) ↔ pos = true) :
    kaufmanV0Rot n pos a bDual *ᵥ kaufmanPhiDown n a bDual ((k : ℝ) * Real.pi / n) =
      (Real.exp (-kaufmanGammaAngle a bDual ((k : ℝ) * Real.pi / n)) : ℂ) •
        kaufmanPhiDown n a bDual ((k : ℝ) * Real.pi / n) :=
  kaufmanV0Rot_mulVec_blochVec hn pos a bDual _ _ _ (exp_mode_bc hn pos k hk)
    (kaufmanMk_mulVec_ukDown _ _ _)

end Papers.arxiv_2504_09661
