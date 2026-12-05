module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Masyutka, Mikhail Moklyachuk,
   Maria Sidei, "Interpolation Problem for Multidimensional Stationary Processes with Missing
   Observations", arXiv:2511.07240, https://arxiv.org/abs/2511.07240. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2511_07240.SpectralL2

/-!
# Hilbert Space Projection and Spectral Orthogonality Equation

Formalization of the Kolmogorov Hilbert-space orthogonal projection characterization and spectral
orthogonality equation (`\label{cond2}`) in Section 2 of Masyutka, Moklyachuk, and Sidei,
*Interpolation Problem for Multidimensional Stationary Processes with Missing Observations*
(`arXiv:2511.07240`, *Stat. Optim. Inf. Comput.* 7 (2019), 118–136).

## Main declarations

* `basisExpVec`, `basisExpVec_apply`, `quadForm_basisExpVec`, `inSpectralL2_basisExpVec`,
  `mem_observedSpectralSubspace_basisExpVec`: exponential-type generators
  $e^{it\lambda}\delta_k \in L_2^s(W)$ for $t \in \mathbb{R} \setminus S$.
* `zero_mem_observedSpectralSubspace`, `smul_mem_observedSpectralSubspace`,
  `add_mem_observedSpectralSubspace`, `sub_mem_observedSpectralSubspace`: $\mathbb{C}$-subspace
  closure of $L_2^s(W)$.
* `spectralWeightedInner_basisExpVec`, `mseFunctional_add_expansion`: Fourier evaluation against
  exponential generators and quadratic expansion of $\Delta(h + \eta; F, G)$.
* `orthogonalityCond_of_isMinOn_mseFunctional`, `isMinOn_mseFunctional_of_orthogonalityCond`:
  necessary and sufficient characterization of mean-square optimal estimators in $L_2^s(F + G)$ via
  the spectral orthogonality equation (`\label{cond2}`).
* `hilbert_starProjection_orthogonality`: derivation of (`\label{cond2}`) from Kolmogorov's
  orthogonal projection `Submodule.starProjection` in $L_2(\Omega, \mathcal{F}, P)$.

## Source correspondence

Corresponds to `ArXiv-SOIC-2018-mult-int-proc.tex`
(`arXiv:2511.07240`), Section 2 (projection onto $H^s(\xi + \eta)$ and `\label{cond2}`).
-/

public section

open Complex ComplexConjugate Filter MeasureTheory
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2511_07240

section ObservationSubspaceProjection

/-- Elementary exponential generator $e^{it\lambda}\delta_k$ in $L_2^s(W)$. -/
@[expose] noncomputable def basisExpVec {ι : Type*} (t : ℝ) (k : ι) (lam : ℝ) (r : ι) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) * (by classical exact if r = k then 1 else 0)

@[simp]
lemma basisExpVec_apply {ι : Type*} (t : ℝ) (k : ι) (lam : ℝ) (r : ι) :
    basisExpVec t k lam r =
      Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) *
        (by classical exact if r = k then 1 else 0) := rfl

variable {ι : Type*} [Fintype ι]

/-- Evaluation of $u^\top W(\lambda) \overline{e^{it\lambda}\delta_r}$. -/
theorem quadForm_basisExpVec (W : Matrix ι ι ℂ) (u : ι → ℂ) (t lam : ℝ) (r : ι) :
    quadForm W u (basisExpVec t r lam) =
      (∑ k : ι, u k * W k r) * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) := by
  classical
  rw [quadForm_def]
  have hinner : ∀ k : ι,
      (∑ l : ι, u k * W k l * star (basisExpVec t r lam l)) =
        u k * W k r * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) := by
    intro k
    rw [Finset.sum_eq_single r]
    · simp only [basisExpVec_apply, ↓reduceIte, mul_one, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    · intro l _ hlr; simp [basisExpVec_apply, hlr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hsum : (∑ k : ι, ∑ l : ι, u k * W k l * star (basisExpVec t r lam l)) =
      ∑ k : ι, u k * W k r * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) :=
    Finset.sum_congr rfl fun k _ ↦ hinner k
  rw [hsum, ← Finset.sum_mul]

/-- The generator $e^{it\lambda}\delta_k$ lies in $L_2(W)$ for any spectral density $W$. -/
theorem inSpectralL2_basisExpVec {W : ℝ → Matrix ι ι ℂ}
    (hW : IsSpectralDensityMatrix W) (t : ℝ) (k : ι) :
    InSpectralL2 W (basisExpVec t k) := by
  classical
  rw [inSpectralL2_iff]
  refine ⟨fun r ↦ by simp only [basisExpVec_apply]; fun_prop, ?_⟩
  have heq : (fun lam : ℝ ↦ (quadForm (W lam) (basisExpVec t k lam) (basisExpVec t k lam)).re) =
      fun lam : ℝ ↦ (W lam k k).re := by
    funext lam
    rw [quadForm_basisExpVec]
    have hsum : (∑ j : ι, basisExpVec t k lam j * W lam j k) =
        Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) * W lam k k := by
      rw [Finset.sum_eq_single k]
      · simp [basisExpVec_apply]
      · intro j _ hjk; simp [basisExpVec_apply, hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum]
    have hexp : Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) *
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
    have hmul : Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) * W lam k k *
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) = W lam k k := by
      calc
        Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) * W lam k k *
            Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))
          = (Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) *
              Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) * W lam k k := by ring
        _ = W lam k k := by rw [hexp, one_mul]
    rw [hmul]
  rw [heq]
  exact (hW.integrable k k).re

/-- For $t \notin S$, $e^{it\lambda}\delta_k \in L_2^s(W)$. -/
theorem mem_observedSpectralSubspace_basisExpVec {s : ℕ} {M N : Fin s → ℝ}
    {W : ℝ → Matrix ι ι ℂ} (hW : IsSpectralDensityMatrix W)
    {t : ℝ} (ht : t ∉ missingSet M N) (k : ι) :
    basisExpVec t k ∈ observedSpectralSubspace M N W := by
  classical
  rw [mem_observedSpectralSubspace_iff]
  refine ⟨inSpectralL2_basisExpVec hW t k, fun ε hε ↦ ?_⟩
  refine ⟨1, fun _ ↦ t, fun _ ↦ k, fun _ ↦ 1, fun _ ↦ ht, ?_⟩
  have hzero : (fun lam r ↦ basisExpVec t k lam r -
      ∑ j : Fin 1, (1 : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) *
        (by classical exact if r = k then 1 else 0)) = 0 := by
    ext lam r; simp [basisExpVec_apply]
  rw [hzero, spectralWeightedNormSq_def]; simp [hε]

/-- Zero belongs to $L_2^s(W)$. -/
theorem zero_mem_observedSpectralSubspace {s : ℕ} (M N : Fin s → ℝ) (W : ℝ → Matrix ι ι ℂ) :
    (0 : ℝ → ι → ℂ) ∈ observedSpectralSubspace M N W := by
  rw [mem_observedSpectralSubspace_iff]
  exact ⟨inSpectralL2_zero W, fun _ hε ↦
    ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j,
      by simp [spectralWeightedNormSq_def, quadForm_def, hε]⟩⟩

/-- $L_2^s(W)$ is closed under scalar multiplication. -/
theorem smul_mem_observedSpectralSubspace {s : ℕ} {M N : Fin s → ℝ}
    {W : ℝ → Matrix ι ι ℂ} (c : ℂ) {h : ℝ → ι → ℂ} (hh : h ∈ observedSpectralSubspace M N W) :
    c • h ∈ observedSpectralSubspace M N W := by
  by_cases hc : c = 0
  · subst hc; simpa using zero_mem_observedSpectralSubspace M N W
  · rw [mem_observedSpectralSubspace_iff] at hh ⊢
    refine ⟨hh.1.smul c, fun ε hε ↦ ?_⟩
    have hc2 : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
    obtain ⟨n, t, k, α, ht, happrox⟩ := hh.2 (ε / ‖c‖ ^ 2) (div_pos hε hc2)
    refine ⟨n, t, k, fun j ↦ c * α j, ht, ?_⟩
    set diff : ℝ → ι → ℂ := fun lam r ↦ h lam r - ∑ j : Fin n, α j *
      Complex.exp (Complex.I * (t j : ℂ) * (lam : ℂ)) *
        (by classical exact if r = k j then 1 else 0)
    have hdiff_eq : (fun lam r ↦ (c • h) lam r - ∑ j : Fin n, (c * α j) *
        Complex.exp (Complex.I * (t j : ℂ) * (lam : ℂ)) *
          (by classical exact if r = k j then 1 else 0)) = c • diff := by
      ext lam r
      simp only [diff, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff_eq, spectralWeightedNormSq_def]
    have hquad_eq : (fun lam ↦ (quadForm (W lam) ((c • diff) lam) ((c • diff) lam)).re) =
        fun lam ↦ ‖c‖ ^ 2 * (quadForm (W lam) (diff lam) (diff lam)).re := by
      funext lam
      rw [Pi.smul_apply, quadForm_smul_left, quadForm_smul_right, ← mul_assoc,
        Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [hquad_eq, integral_const_mul]
    have hmul_assoc : (2 * Real.pi)⁻¹ * (‖c‖ ^ 2 *
        ∫ lam, (quadForm (W lam) (diff lam) (diff lam)).re) =
        ‖c‖ ^ 2 * spectralWeightedNormSq W diff := by rw [spectralWeightedNormSq_def]; ring
    rw [hmul_assoc]
    exact (lt_div_iff₀' hc2).mp happrox

/-- $L_2^s(W)$ is closed under addition. -/
theorem add_mem_observedSpectralSubspace {s : ℕ} {M N : Fin s → ℝ}
    {W : ℝ → Matrix ι ι ℂ} (hW : IsSpectralDensityMatrix W)
    {h₁ h₂ : ℝ → ι → ℂ} (hh₁ : h₁ ∈ observedSpectralSubspace M N W)
    (hh₂ : h₂ ∈ observedSpectralSubspace M N W) :
    h₁ + h₂ ∈ observedSpectralSubspace M N W := by
  rw [mem_observedSpectralSubspace_iff] at hh₁ hh₂ ⊢
  refine ⟨hh₁.1.add hW hh₂.1, fun ε hε ↦ ?_⟩
  obtain ⟨n₁, t₁, k₁, α₁, ht₁, ha₁⟩ := hh₁.2 (ε / 4) (by linarith)
  obtain ⟨n₂, t₂, k₂, α₂, ht₂, ha₂⟩ := hh₂.2 (ε / 4) (by linarith)
  refine ⟨n₁ + n₂, Fin.append t₁ t₂, Fin.append k₁ k₂, Fin.append α₁ α₂, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa [Fin.append_left] using ht₁ i
    · simpa [Fin.append_right] using ht₂ i
  · set d₁ : ℝ → ι → ℂ := fun lam r ↦ h₁ lam r - ∑ j : Fin n₁, α₁ j *
      Complex.exp (Complex.I * (t₁ j : ℂ) * (lam : ℂ)) *
        (by classical exact if r = k₁ j then 1 else 0)
    set d₂ : ℝ → ι → ℂ := fun lam r ↦ h₂ lam r - ∑ j : Fin n₂, α₂ j *
      Complex.exp (Complex.I * (t₂ j : ℂ) * (lam : ℂ)) *
        (by classical exact if r = k₂ j then 1 else 0)
    have hdiff_eq : (fun lam r ↦ (h₁ + h₂) lam r - ∑ j : Fin (n₁ + n₂),
        Fin.append α₁ α₂ j *
          Complex.exp (Complex.I * ((Fin.append t₁ t₂ j : ℝ) : ℂ) * (lam : ℂ)) *
            (by classical exact if r = Fin.append k₁ k₂ j then 1 else 0)) = d₁ + d₂ := by
      ext lam r
      have hk1 : ∀ x, Fin.append k₁ k₂ (Fin.castAdd n₂ x) = k₁ x := Fin.append_left k₁ k₂
      have hk2 : ∀ x, Fin.append k₁ k₂ (Fin.natAdd n₁ x) = k₂ x := Fin.append_right k₁ k₂
      have hs1 : (∑ x : Fin n₁, α₁ x * Complex.exp (Complex.I * (t₁ x : ℂ) * (lam : ℂ)) *
          (by classical exact if r = Fin.append k₁ k₂ (Fin.castAdd n₂ x) then 1 else 0)) =
          ∑ x : Fin n₁, α₁ x * Complex.exp (Complex.I * (t₁ x : ℂ) * (lam : ℂ)) *
            (by classical exact if r = k₁ x then 1 else 0) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hk1]
      have hs2 : (∑ x : Fin n₂, α₂ x * Complex.exp (Complex.I * (t₂ x : ℂ) * (lam : ℂ)) *
          (by classical exact if r = Fin.append k₁ k₂ (Fin.natAdd n₁ x) then 1 else 0)) =
          ∑ x : Fin n₂, α₂ x * Complex.exp (Complex.I * (t₂ x : ℂ) * (lam : ℂ)) *
            (by classical exact if r = k₂ x then 1 else 0) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hk2]
      simp only [d₁, d₂, Pi.add_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
        hs1, hs2]
      ring
    have hfin_in : ∀ {m : ℕ} (tm : Fin m → ℝ) (km : Fin m → ι) (αm : Fin m → ℂ),
        InSpectralL2 W (fun lam r ↦ ∑ j : Fin m, αm j *
          Complex.exp (Complex.I * (tm j : ℂ) * (lam : ℂ)) *
            (by classical exact if r = km j then 1 else 0)) := by
      intro m tm km αm
      have heq : (fun (lam : ℝ) (r : ι) ↦ ∑ j : Fin m, αm j *
          Complex.exp (Complex.I * (tm j : ℂ) * (lam : ℂ)) *
            (by classical exact if r = km j then 1 else 0)) =
          ∑ j : Fin m, αm j • basisExpVec (tm j) (km j) := by
        ext lam r; simp [Finset.sum_apply, basisExpVec_apply]
      rw [heq]
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simpa using inSpectralL2_zero W
      | insert a S ha ih =>
        rw [Finset.sum_insert ha]
        exact ((inSpectralL2_basisExpVec hW (tm a) (km a)).smul (αm a)).add hW ih
    have hd₁_in : InSpectralL2 W d₁ := hh₁.1.sub hW (hfin_in t₁ k₁ α₁)
    have hd₂_in : InSpectralL2 W d₂ := hh₂.1.sub hW (hfin_in t₂ k₂ α₂)
    rw [hdiff_eq]
    have h1 := spectralWeightedNormSq_add hW hd₁_in hd₂_in
    have h2 := spectralWeightedNormSq_sub hW hd₁_in hd₂_in
    have h3 := spectralWeightedNormSq_nonneg hW (d₁ - d₂)
    linarith

/-- $L_2^s(W)$ is closed under subtraction. -/
theorem sub_mem_observedSpectralSubspace {s : ℕ} {M N : Fin s → ℝ}
    {W : ℝ → Matrix ι ι ℂ} (hW : IsSpectralDensityMatrix W)
    {h₁ h₂ : ℝ → ι → ℂ} (hh₁ : h₁ ∈ observedSpectralSubspace M N W)
    (hh₂ : h₂ ∈ observedSpectralSubspace M N W) :
    h₁ - h₂ ∈ observedSpectralSubspace M N W := by
  have hneg : h₁ - h₂ = h₁ + (-1 : ℂ) • h₂ := by ext lam k; simp [sub_eq_add_neg]
  rw [hneg]
  exact add_mem_observedSpectralSubspace hW hh₁ (smul_mem_observedSpectralSubspace (-1) hh₂)

/-- Inner product against $e^{it\lambda}\delta_r$ equals the Fourier integral of
$\sum_k g(\lambda)_k W(\lambda)_{kr}$. -/
theorem spectralWeightedInner_basisExpVec (W : ℝ → Matrix ι ι ℂ)
    (g : ℝ → ι → ℂ) (t : ℝ) (r : ι) :
    spectralWeightedInner W g (basisExpVec t r) =
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
        (∑ k : ι, g lam k * W lam k r) * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) := by
  rw [spectralWeightedInner_def]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ quadForm_basisExpVec _ _ t lam r)

/-- Exact quadratic expansion of $\Delta(h + \eta; F, G)$ for $h, \eta \in L_2(F + G)$. -/
theorem mseFunctional_add_expansion {F G : ℝ → Matrix ι ι ℂ}
    (hF : IsSpectralDensityMatrix F) (hG : IsSpectralDensityMatrix G)
    {As h η : ℝ → ι → ℂ} (hAs : InSpectralL2 F As)
    (hh : InSpectralL2 (fun lam ↦ F lam + G lam) h)
    (hη : InSpectralL2 (fun lam ↦ F lam + G lam) η) :
    mseFunctional As (h + η) F G =
      mseFunctional As h F G -
        2 * (spectralWeightedInner F As η -
          spectralWeightedInner (fun lam ↦ F lam + G lam) h η).re +
        spectralWeightedNormSq (fun lam ↦ F lam + G lam) η := by
  obtain ⟨hhF, hhG⟩ := (inSpectralL2_add_iff_left_right hF hG h).mp hh
  obtain ⟨hηF, hηG⟩ := (inSpectralL2_add_iff_left_right hF hG η).mp hη
  have hsub_eq : (fun lam ↦ As lam - (h + η) lam) = (As - h) - η := by
    ext lam k; simp [sub_sub]
  have hAsh_eq : (fun lam ↦ As lam - h lam) = As - h := rfl
  rw [mseFunctional_def, mseFunctional_def, hsub_eq, hAsh_eq,
    spectralWeightedNormSq_sub hF (hAs.sub hF hhF) hηF,
    spectralWeightedNormSq_add hG hhG hηG,
    spectralWeightedInner_sub_left hF hAs hhF hηF]
  have hinner_FG : spectralWeightedInner (fun lam ↦ F lam + G lam) h η =
      spectralWeightedInner F h η + spectralWeightedInner G h η := by
    rw [spectralWeightedInner_def, spectralWeightedInner_def, spectralWeightedInner_def]
    have heq : (fun lam ↦ quadForm (F lam + G lam) (h lam) (η lam)) =
        fun lam ↦ quadForm (F lam) (h lam) (η lam) + quadForm (G lam) (h lam) (η lam) := by
      funext lam; exact quadForm_add_matrix (F lam) (G lam) (h lam) (η lam)
    rw [heq, integral_add (integrable_quadForm_of_inSpectralL2 hF hhF hηF)
      (integrable_quadForm_of_inSpectralL2 hG hhG hηG), mul_add]
  have hnorm_FG : spectralWeightedNormSq (fun lam ↦ F lam + G lam) η =
      spectralWeightedNormSq F η + spectralWeightedNormSq G η := by
    rw [spectralWeightedNormSq_def, spectralWeightedNormSq_def, spectralWeightedNormSq_def]
    have heq : (fun lam ↦ (quadForm (F lam + G lam) (η lam) (η lam)).re) =
        fun lam ↦ (quadForm (F lam) (η lam) (η lam)).re +
          (quadForm (G lam) (η lam) (η lam)).re := by
      funext lam; rw [quadForm_add_matrix, Complex.add_re]
    rw [inSpectralL2_iff] at hηF hηG
    rw [heq, integral_add hηF.2 hηG.2, mul_add]
  rw [hinner_FG, hnorm_FG, Complex.sub_re, Complex.sub_re, Complex.add_re]; ring

/-- **Orthogonality condition (`\label{cond2}`, eq. 261) — necessity**:
if $h \in L_2^s(F + G)$ minimizes $\Delta(h; F, G)$ over $L_2^s(F + G)$, then for all
$t \in \mathbb{R} \setminus S$ and $r \in \iota$,
$\frac{1}{2\pi}\int_{-\infty}^\infty \left[(A_s(\lambda))^\top F(\lambda) -
(h(\lambda))^\top (F(\lambda) + G(\lambda))\right]_r e^{-it\lambda}\,d\lambda = 0$. -/
theorem orthogonalityCond_of_isMinOn_mseFunctional {s : ℕ} {M N : Fin s → ℝ}
    {F G : ℝ → Matrix ι ι ℂ} (hF : IsSpectralDensityMatrix F) (hG : IsSpectralDensityMatrix G)
    {As h : ℝ → ι → ℂ} (hAs : InSpectralL2 F As)
    (hh : h ∈ observedSpectralSubspace M N (fun lam ↦ F lam + G lam))
    (hmin : ∀ h' ∈ observedSpectralSubspace M N (fun lam ↦ F lam + G lam),
      mseFunctional As h F G ≤ mseFunctional As h' F G)
    {t : ℝ} (ht : t ∉ missingSet M N) (r : ι) :
    ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
      (∑ k : ι, (As lam k * F lam k r - h lam k * (F lam + G lam) k r)) *
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) = 0 := by
  have hFG : IsSpectralDensityMatrix (fun lam ↦ F lam + G lam) :=
    ⟨fun k l ↦ (hF.integrable k l).add (hG.integrable k l),
      fun lam ↦ (hF.posSemidef lam).add (hG.posSemidef lam)⟩
  set φ : ℝ → ι → ℂ := basisExpVec t r
  have hφ_sub : φ ∈ observedSpectralSubspace M N (fun lam ↦ F lam + G lam) :=
    mem_observedSpectralSubspace_basisExpVec hFG ht r
  have hh_L2 : InSpectralL2 (fun lam ↦ F lam + G lam) h :=
    ((mem_observedSpectralSubspace_iff M N _ h).mp hh).1
  have hφ_L2 : InSpectralL2 (fun lam ↦ F lam + G lam) φ :=
    ((mem_observedSpectralSubspace_iff M N _ φ).mp hφ_sub).1
  set I : ℂ := spectralWeightedInner F As φ -
    spectralWeightedInner (fun lam ↦ F lam + G lam) h φ
  set N2 : ℝ := spectralWeightedNormSq (fun lam ↦ F lam + G lam) φ
  have hN2 : 0 ≤ N2 := spectralWeightedNormSq_nonneg hFG φ
  have hquad : ∀ z : ℂ, 2 * (star z * I).re ≤ ‖z‖ ^ 2 * N2 := by
    intro z
    have hle := hmin (h + z • φ)
      (add_mem_observedSpectralSubspace hFG hh (smul_mem_observedSpectralSubspace z hφ_sub))
    rw [mseFunctional_add_expansion hF hG hAs hh_L2 (hφ_L2.smul z)] at hle
    have hlin : spectralWeightedInner F As (z • φ) -
        spectralWeightedInner (fun lam ↦ F lam + G lam) h (z • φ) = star z * I := by
      rw [spectralWeightedInner_smul_right, spectralWeightedInner_smul_right]; ring
    have hnorm : spectralWeightedNormSq (fun lam ↦ F lam + G lam) (z • φ) = ‖z‖ ^ 2 * N2 := by
      dsimp only [N2]
      rw [spectralWeightedNormSq_def, spectralWeightedNormSq_def]
      have heq : (fun lam ↦ (quadForm (F lam + G lam) ((z • φ) lam) ((z • φ) lam)).re) =
          fun lam ↦ ‖z‖ ^ 2 * (quadForm (F lam + G lam) (φ lam) (φ lam)).re := by
        funext lam
        rw [Pi.smul_apply, quadForm_smul_left, quadForm_smul_right, ← mul_assoc,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      rw [heq, integral_const_mul]; ring
    rw [hlin, hnorm] at hle; linarith
  have hI0 : I = 0 := by
    set ε : ℝ := (N2 + 1)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
    have hspec := hquad ((ε : ℂ) * I)
    have hre_lhs : (star ((ε : ℂ) * I) * I).re = ε * ‖I‖ ^ 2 := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
    have hnorm_rhs : ‖(ε : ℂ) * I‖ ^ 2 * N2 = ε ^ 2 * ‖I‖ ^ 2 * N2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]; ring
    rw [hre_lhs, hnorm_rhs] at hspec
    have hεN2 : ε * N2 ≤ 1 := by rw [inv_mul_le_iff₀ (by linarith)]; linarith
    have hε_sq : ε ^ 2 * ‖I‖ ^ 2 * N2 ≤ ε * ‖I‖ ^ 2 := by
      have h1 : ε ^ 2 * ‖I‖ ^ 2 * N2 = (ε * N2) * (ε * ‖I‖ ^ 2) := by ring
      rw [h1]
      exact mul_le_of_le_one_left (mul_nonneg hε_pos.le (sq_nonneg ‖I‖)) hεN2
    have hnorm0 : ‖I‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖I‖, hε_pos]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  obtain ⟨hφF, _⟩ := (inSpectralL2_add_iff_left_right hF hG φ).mp hφ_L2
  have hint1 : Integrable (fun lam ↦
      (∑ k : ι, As lam k * F lam k r) * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) :=
    (integrable_quadForm_of_inSpectralL2 hF hAs hφF).congr
      (Filter.Eventually.of_forall fun lam ↦ quadForm_basisExpVec _ _ t lam r)
  have hint2 : Integrable (fun lam ↦
      (∑ k : ι, h lam k * (F lam + G lam) k r) *
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) :=
    (integrable_quadForm_of_inSpectralL2 hFG hh_L2 hφ_L2).congr
      (Filter.Eventually.of_forall fun lam ↦ quadForm_basisExpVec _ _ t lam r)
  have hdiff_eq : ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
      (∑ k : ι, (As lam k * F lam k r - h lam k * (F lam + G lam) k r)) *
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) = I := by
    dsimp only [I]
    rw [spectralWeightedInner_basisExpVec, spectralWeightedInner_basisExpVec, ← mul_sub,
      ← integral_sub hint1 hint2]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
    simp only [Finset.sum_sub_distrib, sub_mul]
  rw [hdiff_eq, hI0]

/-- **Orthogonality condition (`\label{cond2}`, eq. 261) — sufficiency**:
if $h \in L_2^s(F + G)$ satisfies the orthogonality equation for all $t \in \mathbb{R} \setminus S$
and $r \in \iota$, then $h$ minimizes $\Delta(\cdot; F, G)$ over $L_2^s(F + G)$. -/
theorem isMinOn_mseFunctional_of_orthogonalityCond {s : ℕ} {M N : Fin s → ℝ}
    {F G : ℝ → Matrix ι ι ℂ} (hF : IsSpectralDensityMatrix F) (hG : IsSpectralDensityMatrix G)
    {As h : ℝ → ι → ℂ} (hAs : InSpectralL2 F As)
    (hh : h ∈ observedSpectralSubspace M N (fun lam ↦ F lam + G lam))
    (horth : ∀ {t : ℝ}, t ∉ missingSet M N → ∀ r : ι,
      ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
        (∑ k : ι, (As lam k * F lam k r - h lam k * (F lam + G lam) k r)) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) = 0)
    {h' : ℝ → ι → ℂ} (hh' : h' ∈ observedSpectralSubspace M N (fun lam ↦ F lam + G lam)) :
    mseFunctional As h F G ≤ mseFunctional As h' F G := by
  have hFG : IsSpectralDensityMatrix (fun lam ↦ F lam + G lam) :=
    ⟨fun k l ↦ (hF.integrable k l).add (hG.integrable k l),
      fun lam ↦ (hF.posSemidef lam).add (hG.posSemidef lam)⟩
  have hh_L2 : InSpectralL2 (fun lam ↦ F lam + G lam) h :=
    ((mem_observedSpectralSubspace_iff M N _ h).mp hh).1
  set η : ℝ → ι → ℂ := h' - h
  have hη_sub : η ∈ observedSpectralSubspace M N (fun lam ↦ F lam + G lam) :=
    sub_mem_observedSpectralSubspace hFG hh' hh
  have hη_L2 : InSpectralL2 (fun lam ↦ F lam + G lam) η :=
    ((mem_observedSpectralSubspace_iff M N _ η).mp hη_sub).1
  have hη_approx := ((mem_observedSpectralSubspace_iff M N _ η).mp hη_sub).2
  obtain ⟨hηF, _⟩ := (inSpectralL2_add_iff_left_right hF hG η).mp hη_L2
  have hbasis_zero : ∀ {t : ℝ}, t ∉ missingSet M N → ∀ r : ι,
      spectralWeightedInner F As (basisExpVec t r) -
        spectralWeightedInner (fun lam ↦ F lam + G lam) h (basisExpVec t r) = 0 := by
    intro t ht r
    obtain ⟨hφF, _⟩ := (inSpectralL2_add_iff_left_right hF hG (basisExpVec t r)).mp
      (inSpectralL2_basisExpVec hFG t r)
    have hint1 : Integrable (fun lam ↦
        (∑ k : ι, As lam k * F lam k r) * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) :=
      (integrable_quadForm_of_inSpectralL2 hF hAs hφF).congr
        (Filter.Eventually.of_forall fun lam ↦ quadForm_basisExpVec _ _ t lam r)
    have hint2 : Integrable (fun lam ↦
        (∑ k : ι, h lam k * (F lam + G lam) k r) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) :=
      (integrable_quadForm_of_inSpectralL2 hFG hh_L2 (inSpectralL2_basisExpVec hFG t r)).congr
        (Filter.Eventually.of_forall fun lam ↦ quadForm_basisExpVec _ _ t lam r)
    rw [spectralWeightedInner_basisExpVec, spectralWeightedInner_basisExpVec, ← mul_sub,
      ← integral_sub hint1 hint2]
    have heq : (fun lam ↦
        (∑ k : ι, As lam k * F lam k r) * Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) -
        (∑ k : ι, h lam k * (F lam + G lam) k r) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ))) =
        fun lam ↦ (∑ k : ι, (As lam k * F lam k r - h lam k * (F lam + G lam) k r)) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) := by
      funext lam; simp only [Finset.sum_sub_distrib, sub_mul]
    rw [heq]; exact horth ht r
  have hη_zero : spectralWeightedInner F As η -
      spectralWeightedInner (fun lam ↦ F lam + G lam) h η = 0 := by
    by_contra hne
    set δ : ℝ := ‖spectralWeightedInner F As η -
      spectralWeightedInner (fun lam ↦ F lam + G lam) h η‖
    have hδ : 0 < δ := norm_pos_iff.mpr hne
    set C : ℝ := Real.sqrt (spectralWeightedNormSq F As) +
      Real.sqrt (spectralWeightedNormSq (fun lam ↦ F lam + G lam) h) + 1
    have hC : 0 < C := by
      have := Real.sqrt_nonneg (spectralWeightedNormSq F As)
      have := Real.sqrt_nonneg (spectralWeightedNormSq (fun lam ↦ F lam + G lam) h)
      linarith
    obtain ⟨n, t, k, α, ht, happrox⟩ := hη_approx ((δ / (2 * C)) ^ 2)
      (sq_pos_of_pos (div_pos hδ (by linarith)))
    set approx : ℝ → ι → ℂ := ∑ j : Fin n, α j • basisExpVec (t j) (k j)
    have hdiff_eq : (fun lam r ↦ η lam r - ∑ j : Fin n, α j *
        Complex.exp (Complex.I * (t j : ℂ) * (lam : ℂ)) *
          (by classical exact if r = k j then 1 else 0)) = η - approx := by
      ext lam r; simp [approx, Finset.sum_apply, basisExpVec_apply]
    rw [hdiff_eq] at happrox
    have hfin_inF : ∀ (S₀ : Finset (Fin n)),
        InSpectralL2 F (∑ x ∈ S₀, α x • basisExpVec (t x) (k x)) := by
      intro S₀
      induction S₀ using Finset.induction_on with
      | empty => simpa using inSpectralL2_zero F
      | insert b S' hb ihS =>
        rw [Finset.sum_insert hb]
        exact ((inSpectralL2_basisExpVec hF (t b) (k b)).smul (α b)).add hF ihS
    have hfin_inFG : ∀ (S₀ : Finset (Fin n)),
        InSpectralL2 (fun lam ↦ F lam + G lam) (∑ x ∈ S₀, α x • basisExpVec (t x) (k x)) := by
      intro S₀
      induction S₀ using Finset.induction_on with
      | empty => simpa using inSpectralL2_zero _
      | insert b S' hb ihS =>
        rw [Finset.sum_insert hb]
        exact ((inSpectralL2_basisExpVec hFG (t b) (k b)).smul (α b)).add hFG ihS
    have happrox_in : InSpectralL2 (fun lam ↦ F lam + G lam) approx := hfin_inFG Finset.univ
    have hlin_approx : spectralWeightedInner F As approx -
        spectralWeightedInner (fun lam ↦ F lam + G lam) h approx = 0 := by
      dsimp only [approx]
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp [spectralWeightedInner_def]
      | insert a S ha ih =>
        rw [Finset.sum_insert ha]
        have hstep : spectralWeightedInner F As
              (α a • basisExpVec (t a) (k a) + ∑ x ∈ S, α x • basisExpVec (t x) (k x)) -
            spectralWeightedInner (fun lam ↦ F lam + G lam) h
              (α a • basisExpVec (t a) (k a) + ∑ x ∈ S, α x • basisExpVec (t x) (k x)) =
            star (α a) * (spectralWeightedInner F As (basisExpVec (t a) (k a)) -
              spectralWeightedInner (fun lam ↦ F lam + G lam) h (basisExpVec (t a) (k a))) +
            (spectralWeightedInner F As (∑ x ∈ S, α x • basisExpVec (t x) (k x)) -
              spectralWeightedInner (fun lam ↦ F lam + G lam) h
                (∑ x ∈ S, α x • basisExpVec (t x) (k x))) := by
          simp only [spectralWeightedInner_def, Pi.add_apply, Pi.smul_apply]
          have h1 : ∀ lam, quadForm (F lam) (As lam)
              (α a • basisExpVec (t a) (k a) lam +
                (∑ x ∈ S, α x • basisExpVec (t x) (k x)) lam) =
              star (α a) * quadForm (F lam) (As lam) (basisExpVec (t a) (k a) lam) +
              quadForm (F lam) (As lam)
                ((∑ x ∈ S, α x • basisExpVec (t x) (k x)) lam) := fun lam ↦ by
            rw [quadForm_add_right, quadForm_smul_right]
          have h2 : ∀ lam, quadForm (F lam + G lam) (h lam)
              (α a • basisExpVec (t a) (k a) lam +
                (∑ x ∈ S, α x • basisExpVec (t x) (k x)) lam) =
              star (α a) * quadForm (F lam + G lam) (h lam) (basisExpVec (t a) (k a) lam) +
              quadForm (F lam + G lam) (h lam)
                ((∑ x ∈ S, α x • basisExpVec (t x) (k x)) lam) := fun lam ↦ by
            rw [quadForm_add_right, quadForm_smul_right]
          simp_rw [h1, h2]
          rw [integral_add ((integrable_quadForm_of_inSpectralL2 hF hAs
              (inSpectralL2_basisExpVec hF (t a) (k a))).const_mul _)
              (integrable_quadForm_of_inSpectralL2 hF hAs (hfin_inF S)),
            integral_add ((integrable_quadForm_of_inSpectralL2 hFG hh_L2
              (inSpectralL2_basisExpVec hFG (t a) (k a))).const_mul _)
              (integrable_quadForm_of_inSpectralL2 hFG hh_L2 (hfin_inFG S)),
            integral_const_mul, integral_const_mul]
          ring
        rw [hstep, hbasis_zero (ht a) (k a), ih]; ring
    have hrem_in : InSpectralL2 (fun lam ↦ F lam + G lam) (η - approx) :=
      hη_L2.sub hFG happrox_in
    obtain ⟨hremF, _⟩ := (inSpectralL2_add_iff_left_right hF hG (η - approx)).mp hrem_in
    have hremF_le : spectralWeightedNormSq F (η - approx) ≤
        spectralWeightedNormSq (fun lam ↦ F lam + G lam) (η - approx) := by
      rw [spectralWeightedNormSq_def, spectralWeightedNormSq_def]
      refine mul_le_mul_of_nonneg_left (integral_mono
        ((inSpectralL2_iff F (η - approx)).mp hremF).2
        ((inSpectralL2_iff _ (η - approx)).mp hrem_in).2 fun lam ↦ ?_) (by positivity)
      rw [quadForm_add_matrix, Complex.add_re]
      linarith [quadForm_posSemidef_nonneg (hG.posSemidef lam) ((η - approx) lam)]
    have hsplit : spectralWeightedInner F As η -
        spectralWeightedInner (fun lam ↦ F lam + G lam) h η =
        spectralWeightedInner F As (η - approx) -
          spectralWeightedInner (fun lam ↦ F lam + G lam) h (η - approx) := by
      have hη_eq : η = approx + (η - approx) := (add_sub_cancel approx η).symm
      conv_lhs => rw [hη_eq]
      obtain ⟨happroxF, _⟩ := (inSpectralL2_add_iff_left_right hF hG approx).mp happrox_in
      have h1 : spectralWeightedInner F As (approx + (η - approx)) =
          spectralWeightedInner F As approx + spectralWeightedInner F As (η - approx) := by
        simp only [spectralWeightedInner_def, Pi.add_apply]
        simp_rw [fun lam ↦ quadForm_add_right (F lam) (As lam) (approx lam) ((η - approx) lam)]
        rw [integral_add (integrable_quadForm_of_inSpectralL2 hF hAs happroxF)
          (integrable_quadForm_of_inSpectralL2 hF hAs hremF), mul_add]
      have h2 : spectralWeightedInner (fun lam ↦ F lam + G lam) h (approx + (η - approx)) =
          spectralWeightedInner (fun lam ↦ F lam + G lam) h approx +
            spectralWeightedInner (fun lam ↦ F lam + G lam) h (η - approx) := by
        simp only [spectralWeightedInner_def, Pi.add_apply]
        simp_rw [fun lam ↦
          quadForm_add_right (F lam + G lam) (h lam) (approx lam) ((η - approx) lam)]
        rw [integral_add (integrable_quadForm_of_inSpectralL2 hFG hh_L2 happrox_in)
          (integrable_quadForm_of_inSpectralL2 hFG hh_L2 hrem_in), mul_add]
      rw [h1, h2]; linear_combination hlin_approx
    have hsqrt_rem : Real.sqrt (spectralWeightedNormSq (fun lam ↦ F lam + G lam) (η - approx)) <
        δ / (2 * C) := by
      rw [← Real.sqrt_sq (div_pos hδ (by linarith)).le]
      exact Real.sqrt_lt_sqrt (spectralWeightedNormSq_nonneg hFG _) happrox
    have hbound :
        δ ≤ C * Real.sqrt (spectralWeightedNormSq (fun lam ↦ F lam + G lam) (η - approx)) := by
      dsimp only [δ]; rw [hsplit]
      have hcs1 := norm_spectralWeightedInner_le hF hAs hremF
      have hcs2 := norm_spectralWeightedInner_le hFG hh_L2 hrem_in
      have hsqrt_remF := Real.sqrt_le_sqrt hremF_le
      calc
        ‖spectralWeightedInner F As (η - approx) -
            spectralWeightedInner (fun lam ↦ F lam + G lam) h (η - approx)‖
          ≤ ‖spectralWeightedInner F As (η - approx)‖ +
              ‖spectralWeightedInner (fun lam ↦ F lam + G lam) h (η - approx)‖ := norm_sub_le _ _
        _ ≤ Real.sqrt (spectralWeightedNormSq F As) *
              Real.sqrt (spectralWeightedNormSq F (η - approx)) +
            Real.sqrt (spectralWeightedNormSq (fun lam ↦ F lam + G lam) h) *
              Real.sqrt (spectralWeightedNormSq (fun lam ↦ F lam + G lam) (η - approx)) :=
          add_le_add hcs1 hcs2
        _ ≤ C * Real.sqrt (spectralWeightedNormSq (fun lam ↦ F lam + G lam) (η - approx)) := by
          have := Real.sqrt_nonneg (spectralWeightedNormSq F As)
          have := Real.sqrt_nonneg (spectralWeightedNormSq (fun lam ↦ F lam + G lam) (η - approx))
          nlinarith
    have hlt := mul_lt_mul_of_pos_left hsqrt_rem hC
    have hhalf : C * (δ / (2 * C)) = δ / 2 := by field_simp [hC.ne']
    linarith
  have hadd_eq : h + (h' - h) = h' := add_sub_cancel h h'
  rw [← hadd_eq, mseFunctional_add_expansion hF hG hAs hh_L2 hη_L2,
    hη_zero, Complex.zero_re]
  linarith [spectralWeightedNormSq_nonneg hFG η]

/-- Kolmogorov Hilbert-space projection (`Submodule.starProjection`) implies the spectral
orthogonality equation (`\label{cond2}`). -/
theorem hilbert_starProjection_orthogonality {s : ℕ} {M N : Fin s → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (Φ : (ℝ → ι → ℂ) → (ℝ → ι → ℂ) → H)
    {F G : ℝ → Matrix ι ι ℂ} (hF : IsSpectralDensityMatrix F) (hG : IsSpectralDensityMatrix G)
    {As h : ℝ → ι → ℂ} (hAs : InSpectralL2 F As)
    (hh : InSpectralL2 (fun lam ↦ F lam + G lam) h)
    (hisom : ∀ u₁ u₂ v₁ v₂ : ℝ → ι → ℂ,
      inner ℂ (Φ u₁ u₂) (Φ v₁ v₂) =
        spectralWeightedInner F u₁ v₁ + spectralWeightedInner G u₂ v₂)
    (hsub : Φ As 0 - Φ h h = Φ As 0 - K.starProjection (Φ As 0))
    (hgen : ∀ {t : ℝ}, t ∉ missingSet M N → ∀ r : ι,
      Φ (basisExpVec t r) (basisExpVec t r) ∈ K)
    {t : ℝ} (ht : t ∉ missingSet M N) (r : ι) :
    ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
      (∑ k : ι, (As lam k * F lam k r - h lam k * (F lam + G lam) k r)) *
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) = 0 := by
  have hFG : IsSpectralDensityMatrix (fun lam ↦ F lam + G lam) :=
    ⟨fun k l ↦ (hF.integrable k l).add (hG.integrable k l),
      fun lam ↦ (hF.posSemidef lam).add (hG.posSemidef lam)⟩
  obtain ⟨hhF, hhG⟩ := (inSpectralL2_add_iff_left_right hF hG h).mp hh
  obtain ⟨hφF, hφG⟩ := (inSpectralL2_add_iff_left_right hF hG (basisExpVec t r)).mp
    (inSpectralL2_basisExpVec hFG t r)
  have horth_H := K.starProjection_inner_eq_zero (Φ As 0)
    (Φ (basisExpVec t r) (basisExpVec t r)) (hgen ht r)
  rw [← hsub, inner_sub_left, hisom, hisom,
    spectralWeightedInner_def, spectralWeightedInner_def, spectralWeightedInner_def,
    spectralWeightedInner_def] at horth_H
  have hzero0 : ∫ lam : ℝ, quadForm (G lam) ((0 : ℝ → ι → ℂ) lam) (basisExpVec t r lam) = 0 := by
    simp
  rw [hzero0, mul_zero, add_zero] at horth_H
  have hint1 := integrable_quadForm_of_inSpectralL2 hF hAs hφF
  have hint2 := integrable_quadForm_of_inSpectralL2 hF hhF hφF
  have hint3 := integrable_quadForm_of_inSpectralL2 hG hhG hφG
  have hint23 : Integrable (fun lam : ℝ ↦
      quadForm (F lam) (h lam) (basisExpVec t r lam) +
        quadForm (G lam) (h lam) (basisExpVec t r lam)) := hint2.add hint3
  have hrew : ((2 * Real.pi)⁻¹ : ℂ) * ∫ lam : ℝ,
      (∑ k : ι, (As lam k * F lam k r - h lam k * (F lam + G lam) k r)) *
        Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)) =
      ((2 * Real.pi)⁻¹ : ℂ) *
        (∫ lam : ℝ, quadForm (F lam) (As lam) (basisExpVec t r lam)) -
      (((2 * Real.pi)⁻¹ : ℂ) *
        (∫ lam : ℝ, quadForm (F lam) (h lam) (basisExpVec t r lam)) +
      ((2 * Real.pi)⁻¹ : ℂ) *
        (∫ lam : ℝ, quadForm (G lam) (h lam) (basisExpVec t r lam))) := by
    conv_rhs =>
      rw [← mul_add, ← integral_add hint2 hint3, ← mul_sub, ← integral_sub hint1 hint23]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
    simp only [quadForm_basisExpVec, Matrix.add_apply, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    ring
  rw [hrew]; exact horth_H

end ObservationSubspaceProjection

end Papers.arxiv_2511_07240
