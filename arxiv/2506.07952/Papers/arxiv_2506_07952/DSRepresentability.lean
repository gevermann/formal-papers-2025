module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Orfanides, Tim Hoheisel, Marwa El
   Halabi, "Discrete and Continuous Difference of Submodular Minimization", arXiv:2506.07952
   (arXiv:2506.07952v1), https://arxiv.org/abs/2506.07952. Original paper copyright (c) 2025
   George Orfanides, Tim Hoheisel, Marwa El Halabi, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07952.SmoothSubmodularity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Difference-of-Submodular Representability (`arXiv:2506.07952`)

Normalized strictly submodular quadratic example (`ex:strictDRsub`), finite-domain discrete
DS representability (`prop:DiscreteDSDecomp`), and smooth continuous DS representability
(`prop:LsmoothDSDecomp`) with its `ℓ₁`-Lipschitz gradient and `C²` corollaries from George
Orfanides, Tim Hoheisel, and Marwa El Halabi, *Discrete and Continuous Difference of Submodular
Minimization* (`arXiv:2506.07952v1`).

## Main declarations

- **Strictly submodular quadratic**: `Papers.arxiv_2506_07952.strictSubmodularQuad`,
  `Papers.arxiv_2506_07952.strictSubmodularQuad_dr`,
  `Papers.arxiv_2506_07952.isNormalizedOn_strictSubmodularQuad`,
  `Papers.arxiv_2506_07952.isStrictlySubmodularOn_strictSubmodularQuad`.
- **Discrete DS representability**: `Papers.arxiv_2506_07952.discrete_ds_decomp_explicit`,
  `Papers.arxiv_2506_07952.discrete_ds_decomp_strict`,
  `Papers.arxiv_2506_07952.discrete_ds_decomp`.
- **Smooth DS representability**: `Papers.arxiv_2506_07952.lsmooth_ds_decomp_explicit`,
  `Papers.arxiv_2506_07952.lsmooth_ds_decomp_strict`,
  `Papers.arxiv_2506_07952.lsmooth_ds_decomp`,
  `Papers.arxiv_2506_07952.lsmooth_ds_decomp_of_l1GradLipschitz`,
  `Papers.arxiv_2506_07952.c2_ds_decomp`.

## Source correspondence

- `DSFunctions.tex` & `appendix-proofs.tex`: representability & corollaries.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07952

section Representability

/-- Canonical normalized strictly submodular quadratic (`ex:strictDRsub`,
`DSFunctions.tex:42-51`): `-(1/2) (∑ i, x i)^2 + (1/2) (∑ i, xMin i)^2`. -/
noncomputable def strictSubmodularQuad {n : ℕ} (xMin x : Fin n → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (∑ i, x i) ^ 2 + (1 / 2 : ℝ) * (∑ i, xMin i) ^ 2

theorem strictSubmodularQuad_def {n : ℕ} (xMin x : Fin n → ℝ) :
    strictSubmodularQuad xMin x =
      -(1 / 2 : ℝ) * (∑ i, x i) ^ 2 + (1 / 2 : ℝ) * (∑ i, xMin i) ^ 2 := rfl

private lemma sum_add_smul_single {n : ℕ} (z : Fin n → ℝ) (k : Fin n) (a : ℝ) :
    ∑ m : Fin n, (z + (a • Pi.single k (1 : ℝ) : Fin n → ℝ)) m = (∑ m : Fin n, z m) + a := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

/-- Diminishing-returns identity for `strictSubmodularQuad` (`DSFunctions.tex:50`). -/
theorem strictSubmodularQuad_dr {n : ℕ} (xMin x : Fin n → ℝ) (i j : Fin n) (a_i a_j : ℝ) :
    strictSubmodularQuad xMin (x + a_i • Pi.single i 1) - strictSubmodularQuad xMin x -
        (strictSubmodularQuad xMin (x + a_i • Pi.single i 1 + a_j • Pi.single j 1) -
          strictSubmodularQuad xMin (x + a_j • Pi.single j 1)) = a_i * a_j := by
  simp only [strictSubmodularQuad_def, sum_add_smul_single]; ring

/-- `strictSubmodularQuad xMin` is normalized on any `S` having `xMin` as least element. -/
theorem isNormalizedOn_strictSubmodularQuad {n : ℕ} {S : Set (Fin n → ℝ)} {xMin : Fin n → ℝ}
    (hxMin : xMin ∈ S) (hmin : ∀ x ∈ S, xMin ≤ x) :
    IsNormalizedOn S (strictSubmodularQuad xMin) :=
  (isNormalizedOn_iff _ _).mpr ⟨xMin, hxMin, hmin, by simp [strictSubmodularQuad_def]⟩

/-- `strictSubmodularQuad xMin` is strictly submodular on any `S : Set (Fin n → ℝ)`. -/
theorem isStrictlySubmodularOn_strictSubmodularQuad {n : ℕ} (S : Set (Fin n → ℝ))
    (xMin : Fin n → ℝ) : IsStrictlySubmodularOn S (strictSubmodularQuad xMin) := by
  have huniv : IsStrictlySubmodularOn (Set.univ.pi (fun _ : Fin n ↦ (Set.univ : Set ℝ)))
      (strictSubmodularQuad xMin) := by
    rw [isStrictlySubmodularOn_pi_iff_diminishingReturns]
    intro x _ i j _ a_i a_j hai haj _ _
    have hdr := strictSubmodularQuad_dr xMin x i j a_i a_j
    nlinarith [mul_pos hai haj]
  exact huniv.mono (by simp)

private lemma differentiable_strictSubmodularQuad {n : ℕ} (xMin : Fin n → ℝ) :
    Differentiable ℝ (strictSubmodularQuad xMin) := by
  have hsum : Differentiable ℝ (fun x : Fin n → ℝ ↦ ∑ i, x i) := by fun_prop
  convert! ((hsum.pow 2).const_mul (-(1 / 2 : ℝ))).add (differentiable_const _)

private lemma partialDeriv_strictSubmodularQuad_diff {n : ℕ} (xMin x : Fin n → ℝ)
    (i j : Fin n) (t : ℝ) :
    partialDeriv (strictSubmodularQuad xMin) i x -
        partialDeriv (strictSubmodularQuad xMin) i (x + t • Pi.single j 1) = t := by
  have hpd : ∀ z : Fin n → ℝ, partialDeriv (strictSubmodularQuad xMin) i z = -∑ k, z k := by
    intro z; let S₀ := ∑ k ∈ Finset.univ.erase i, z k
    have hsum_upd : ∀ r : ℝ, ∑ k, Function.update z i r k = S₀ + r := fun r ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ Function.update z i r k) (Finset.mem_univ i)]
      have heq : ∑ k ∈ Finset.univ.erase i, Function.update z i r k = S₀ :=
        Finset.sum_congr rfl fun k hk ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      rw [heq, Function.update_self]; ring
    have hd : HasDerivAt (fun r ↦ -(1 / 2 : ℝ) * (S₀ + r) ^ 2 +
        (1 / 2 : ℝ) * (∑ k, xMin k) ^ 2) (-(S₀ + z i)) (z i) := by
      have h1 := ((hasDerivAt_id' (z i)).const_add S₀).pow 2
      convert (h1.const_mul (-(1 / 2 : ℝ))).add_const ((1 / 2 : ℝ) * (∑ k, xMin k) ^ 2) using 1
      ring
    rw [partialDeriv_def, show (fun r ↦ strictSubmodularQuad xMin (Function.update z i r)) =
        fun r ↦ -(1 / 2 : ℝ) * (S₀ + r) ^ 2 + (1 / 2 : ℝ) * (∑ k, xMin k) ^ 2 from
      funext fun r ↦ by simp [strictSubmodularQuad_def, hsum_upd], hd.deriv]
    linarith [Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)]
  rw [hpd, hpd, sum_add_smul_single]; ring

/-- Constructive explicit DS decomposition for discrete domains (`appendix-proofs.tex:83-96`). -/
theorem discrete_ds_decomp_explicit {n : ℕ} {X : Fin n → Set ℝ}
    {F Htilde : (Fin n → ℝ) → ℝ} {α β : ℝ}
    (hα : α ≤ 0) (hβ : 0 < β) (hFnorm : IsNormalizedOn (Set.univ.pi X) F)
    (hHnorm : IsNormalizedOn (Set.univ.pi X) Htilde)
    (hFdr : ∀ x ∈ Set.univ.pi X, ∀ i j : Fin n, i ≠ j → ∀ a_i a_j : ℝ, 0 < a_i → 0 < a_j →
      x + a_i • Pi.single i 1 ∈ Set.univ.pi X → x + a_j • Pi.single j 1 ∈ Set.univ.pi X →
      α ≤ F (x + a_i • Pi.single i 1) - F x -
        F (x + a_i • Pi.single i 1 + a_j • Pi.single j 1) + F (x + a_j • Pi.single j 1))
    (hHdr : ∀ x ∈ Set.univ.pi X, ∀ i j : Fin n, i ≠ j → ∀ a_i a_j : ℝ, 0 < a_i → 0 < a_j →
      x + a_i • Pi.single i 1 ∈ Set.univ.pi X → x + a_j • Pi.single j 1 ∈ Set.univ.pi X →
      β ≤ Htilde (x + a_i • Pi.single i 1) - Htilde x -
        Htilde (x + a_i • Pi.single i 1 + a_j • Pi.single j 1) +
        Htilde (x + a_j • Pi.single j 1))
    (hHstrict : IsStrictlySubmodularOn (Set.univ.pi X) Htilde) :
    let c := |α| / β; let G := fun x ↦ F x + c * Htilde x; let H := fun x ↦ c * Htilde x
    IsNormalizedOn (Set.univ.pi X) G ∧ IsNormalizedOn (Set.univ.pi X) H ∧
      IsSubmodularOn (Set.univ.pi X) G ∧ IsSubmodularOn (Set.univ.pi X) H ∧
      (∀ x ∈ Set.univ.pi X, F x = G x - H x) := by
  intro c G H
  rw [isNormalizedOn_iff] at hFnorm hHnorm
  rcases hFnorm with ⟨x₁, hx₁, hmin₁, hF0⟩; rcases hHnorm with ⟨x₂, hx₂, hmin₂, hH0⟩
  obtain rfl : x₁ = x₂ := le_antisymm (hmin₁ x₂ hx₂) (hmin₂ x₁ hx₁)
  have hc0 : 0 ≤ c := div_nonneg (abs_nonneg α) hβ.le
  refine ⟨(isNormalizedOn_iff _ _).mpr ⟨x₁, hx₁, hmin₁, by simp [G, hF0, hH0]⟩,
    (isNormalizedOn_iff _ _).mpr ⟨x₁, hx₁, hmin₁, by simp [H, hH0]⟩, ?_,
    hHstrict.isSubmodularOn.smul_nonneg hc0, fun x _ ↦ by simp [G, H]⟩
  rw [isSubmodularOn_pi_iff_diminishingReturns]
  intro x hx i j hij a_i a_j hai haj hxi hxj
  have hF' := hFdr x hx i j hij a_i a_j hai haj hxi hxj
  have hH' := hHdr x hx i j hij a_i a_j hai haj hxi hxj
  have hc_eq : c * β = -α := by
    rw [show c = |α| / β from rfl, div_mul_cancel₀ _ hβ.ne', abs_of_nonpos hα]
  have hmul := mul_le_mul_of_nonneg_left hH' hc0; simp only [G]; linarith

private lemma discrete_min_gap {n : ℕ} {X : Fin n → Set ℝ} (hX : ∀ i, (X i).Finite) :
    ∃ dMin : ℝ, 0 < dMin ∧ ∀ i, ∀ u ∈ X i, ∀ v ∈ X i, u < v → dMin ≤ v - u := by
  classical
  have hgap : ∀ i : Fin n, ∃ d : ℝ, 0 < d ∧ ∀ u ∈ X i, ∀ v ∈ X i, u < v → d ≤ v - u := by
    intro i; let si := (hX i).toFinset
    let diffs := ((si ×ˢ si).filter (fun p : ℝ × ℝ ↦ p.1 < p.2)).image (fun p ↦ p.2 - p.1)
    by_cases hd : diffs.Nonempty
    · refine ⟨diffs.min' hd, ?_, fun u hu v hv huv ↦ Finset.min'_le _ _
        (Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(hX i).mem_toFinset.mpr hu,
            (hX i).mem_toFinset.mpr hv⟩, huv⟩, rfl⟩)⟩
      obtain ⟨p, hp, _⟩ := Finset.mem_image.mp (Finset.min'_mem diffs hd)
      linarith [(Finset.mem_filter.mp hp).2]
    · exact ⟨1, zero_lt_one, fun u hu v hv huv ↦ absurd ⟨v - u, Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(hX i).mem_toFinset.mpr hu, (hX i).mem_toFinset.mpr hv⟩, huv⟩, rfl⟩⟩ hd⟩
  choose d hdpos hdle using hgap
  by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
  · refine ⟨(Finset.univ : Finset (Fin n)).inf' hne d, ?_, fun i u hu v hv huv ↦
      (Finset.inf'_le d (Finset.mem_univ i)).trans (hdle i u hu v hv huv)⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne d; exact hi ▸ hdpos i
  · exact ⟨1, zero_lt_one, fun i ↦ absurd ⟨i, Finset.mem_univ i⟩ hne⟩

/-- Every normalized function on a finite product lattice admits a strict DS decomposition. -/
theorem discrete_ds_decomp_strict {n : ℕ} {X : Fin n → Set ℝ}
    (hX : ∀ i, (X i).Finite ∧ (X i).Nonempty) {F : (Fin n → ℝ) → ℝ}
    (hFnorm : IsNormalizedOn (Set.univ.pi X) F) :
    ∃ G H : (Fin n → ℝ) → ℝ,
      IsNormalizedOn (Set.univ.pi X) G ∧ IsNormalizedOn (Set.univ.pi X) H ∧
      IsStrictlySubmodularOn (Set.univ.pi X) G ∧ IsStrictlySubmodularOn (Set.univ.pi X) H ∧
      ∀ x ∈ Set.univ.pi X, F x = G x - H x := by
  classical
  have hpiFin : (Set.univ.pi X).Finite :=
    (Set.Finite.pi' fun i ↦ (hX i).1).subset fun f hf i ↦ hf i (Set.mem_univ i)
  let S_fin : Finset (Fin n → ℝ) := hpiFin.toFinset
  rw [isNormalizedOn_iff] at hFnorm
  rcases hFnorm with ⟨xMin, hxMin, hmin, hF0⟩
  let M : ℝ := S_fin.sup' ⟨xMin, hpiFin.mem_toFinset.mpr hxMin⟩ (fun x ↦ |F x|)
  have hM : ∀ x ∈ Set.univ.pi X, |F x| ≤ M := fun x hx ↦
    Finset.le_sup' (fun z ↦ |F z|) (hpiFin.mem_toFinset.mpr hx)
  let α : ℝ := -(4 * M + 1); have hα_neg : α < 0 := by
    have hM0 : 0 ≤ M := (abs_nonneg (F xMin)).trans (hM xMin hxMin); linarith
  obtain ⟨dMin, hdMin_pos, hdMin_le⟩ := discrete_min_gap (fun i ↦ (hX i).1)
  let β : ℝ := dMin * dMin; have hβ : 0 < β := mul_pos hdMin_pos hdMin_pos
  let Htilde := strictSubmodularQuad xMin; let c : ℝ := |α| / β
  have hc_pos : 0 < c := div_pos (abs_pos.mpr hα_neg.ne) hβ
  refine ⟨fun x ↦ F x + c * Htilde x, fun x ↦ c * Htilde x,
    (isNormalizedOn_iff _ _).mpr
      ⟨xMin, hxMin, hmin, by simp [Htilde, strictSubmodularQuad_def, hF0]⟩,
    (isNormalizedOn_iff _ _).mpr ⟨xMin, hxMin, hmin, by simp [Htilde, strictSubmodularQuad_def]⟩,
    ?_, (isStrictlySubmodularOn_strictSubmodularQuad (Set.univ.pi X) xMin).smul_pos hc_pos,
    fun x _ ↦ by ring⟩
  rw [isStrictlySubmodularOn_pi_iff_diminishingReturns]
  intro x hx i j hij a_i a_j hai haj hxi hxj
  have hxi' : x i + a_i ∈ X i := by simpa using hxi i (Set.mem_univ i)
  have hxj' : x j + a_j ∈ X j := by simpa using hxj j (Set.mem_univ j)
  have hxij : x + a_i • Pi.single i 1 + a_j • Pi.single j 1 ∈ Set.univ.pi X := fun k _ ↦ by
    by_cases hki : k = i
    · subst hki; simpa [hij] using hxi'
    · by_cases hkj : k = j
      · subst hkj; simpa [hij.symm] using hxj'
      · simpa [hki, hkj] using hx k (Set.mem_univ k)
  have hF_bd : α < F (x + a_i • Pi.single i 1) - F x -
      F (x + a_i • Pi.single i 1 + a_j • Pi.single j 1) + F (x + a_j • Pi.single j 1) := by
    have b1 := (abs_le.mp (hM _ hxi)).1; have b2 := (abs_le.mp (hM _ hx)).2
    have b3 := (abs_le.mp (hM _ hxij)).2; have b4 := (abs_le.mp (hM _ hxj)).1; linarith
  have hai_ge : dMin ≤ a_i := by
    simpa using hdMin_le i (x i) (hx i (Set.mem_univ i)) (x i + a_i) hxi' (by linarith)
  have haj_ge : dMin ≤ a_j := by
    simpa using hdMin_le j (x j) (hx j (Set.mem_univ j)) (x j + a_j) hxj' (by linarith)
  have hmul : c * β ≤ c * (Htilde (x + a_i • Pi.single i 1) - Htilde x -
      (Htilde (x + a_i • Pi.single i 1 + a_j • Pi.single j 1) -
        Htilde (x + a_j • Pi.single j 1))) := by
    dsimp only [Htilde]; rw [strictSubmodularQuad_dr]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hai_ge haj_ge hdMin_pos.le (by linarith)) hc_pos.le
  have hcβ : c * β = -α := by simp only [c]; rw [div_mul_cancel₀ _ hβ.ne', abs_of_neg hα_neg]
  linarith

/-- **Discrete DS representability**: every normalized function on a finite product lattice
is DS on `Set.univ.pi X`. -/
theorem discrete_ds_decomp {n : ℕ} {X : Fin n → Set ℝ}
    (hX : ∀ i, (X i).Finite ∧ (X i).Nonempty) {F : (Fin n → ℝ) → ℝ}
    (hFnorm : IsNormalizedOn (Set.univ.pi X) F) : IsDSOn (Set.univ.pi X) F :=
  let ⟨G, H, hGn, hHn, hGs, hHs, heq⟩ := discrete_ds_decomp_strict hX hFnorm
  (isDSOn_iff _ _).mpr ⟨G, H, hGn, hHn, hGs.isSubmodularOn, hHs.isSubmodularOn, heq⟩

/-- Constructive explicit DS decomposition for smooth functions on `boxIcc a b`. -/
theorem lsmooth_ds_decomp_explicit {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hFdiff : DifferentiableOn ℝ F U)
    (hFnorm : IsNormalizedOn (boxIcc a b) F) {L_F : ℝ} (hLF0 : 0 ≤ L_F)
    (hLF : ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ, 0 < t →
      x + t • Pi.single j 1 ∈ boxIcc a b →
      -L_F * t ≤ partialDeriv F i x - partialDeriv F i (x + t • Pi.single j 1)) :
    let G := fun x ↦ F x + L_F * strictSubmodularQuad a x
    let H := fun x ↦ L_F * strictSubmodularQuad a x
    IsNormalizedOn (boxIcc a b) G ∧ IsNormalizedOn (boxIcc a b) H ∧
      IsSubmodularOn (boxIcc a b) G ∧ IsSubmodularOn (boxIcc a b) H ∧
      (∀ x ∈ boxIcc a b, F x = G x - H x) := by
  intro G H
  rw [isNormalizedOn_iff] at hFnorm
  rcases hFnorm with ⟨xMin, hxMin, hmin, hF0⟩
  have hxa : xMin = a := le_antisymm (hmin a ((mem_boxIcc_iff a b a).mpr fun i ↦ ⟨le_rfl, hab i⟩))
    (fun i ↦ ((mem_boxIcc_iff a b xMin).mp hxMin i).1)
  subst hxa
  have hGdiff : DifferentiableOn ℝ G U :=
    hFdiff.add ((differentiable_strictSubmodularQuad xMin).differentiableOn.const_mul L_F)
  refine ⟨(isNormalizedOn_iff _ _).mpr
      ⟨xMin, hxMin, hmin, by simp [G, strictSubmodularQuad_def, hF0]⟩,
    (isNormalizedOn_iff _ _).mpr ⟨xMin, hxMin, hmin, by simp [H, strictSubmodularQuad_def]⟩, ?_,
    (isStrictlySubmodularOn_strictSubmodularQuad (boxIcc xMin b) xMin).isSubmodularOn.smul_nonneg
      hLF0, fun x _ ↦ by simp [G, H]⟩
  refine isSubmodularOn_boxIcc_of_partialDeriv hU hsub hGdiff fun x hx i j hij t ht hxt ↦ ?_
  rw [partialDeriv_add_smul (hFdiff.differentiableAt (hU.mem_nhds (hsub hx)))
      ((differentiable_strictSubmodularQuad xMin) x),
    partialDeriv_add_smul (hFdiff.differentiableAt (hU.mem_nhds (hsub hxt)))
      ((differentiable_strictSubmodularQuad xMin) (x + t • Pi.single j 1))]
  have hmul : L_F * partialDeriv (strictSubmodularQuad xMin) i x -
      L_F * partialDeriv (strictSubmodularQuad xMin) i (x + t • Pi.single j 1) = L_F * t := by
    rw [← mul_sub, partialDeriv_strictSubmodularQuad_diff]
  linarith [hLF x hx i j hij t ht hxt]

/-- Every normalized smooth function on `boxIcc a b` with one-sided cross-coordinate partial
derivative Lipschitz bound admits a strict DS decomposition. -/
theorem lsmooth_ds_decomp_strict {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hFdiff : DifferentiableOn ℝ F U)
    (hFnorm : IsNormalizedOn (boxIcc a b) F)
    (hLF : ∃ L_F ≥ 0, ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ, 0 < t →
      x + t • Pi.single j 1 ∈ boxIcc a b →
      -L_F * t ≤ partialDeriv F i x - partialDeriv F i (x + t • Pi.single j 1)) :
    ∃ G H : (Fin n → ℝ) → ℝ,
      IsNormalizedOn (boxIcc a b) G ∧ IsNormalizedOn (boxIcc a b) H ∧
      IsStrictlySubmodularOn (boxIcc a b) G ∧ IsStrictlySubmodularOn (boxIcc a b) H ∧
      ∀ x ∈ boxIcc a b, F x = G x - H x := by
  obtain ⟨L_F, _, hLF'⟩ := hLF; let L' : ℝ := L_F + 1; have hL'pos : 0 < L' := by linarith
  rw [isNormalizedOn_iff] at hFnorm
  rcases hFnorm with ⟨xMin, hxMin, hmin, hF0⟩
  have hxa : xMin = a := le_antisymm (hmin a ((mem_boxIcc_iff a b a).mpr fun i ↦ ⟨le_rfl, hab i⟩))
    (fun i ↦ ((mem_boxIcc_iff a b xMin).mp hxMin i).1)
  subst hxa
  let G : (Fin n → ℝ) → ℝ := fun x ↦ F x + L' * strictSubmodularQuad xMin x
  let H : (Fin n → ℝ) → ℝ := fun x ↦ L' * strictSubmodularQuad xMin x
  have hGdiff : DifferentiableOn ℝ G U :=
    hFdiff.add ((differentiable_strictSubmodularQuad xMin).differentiableOn.const_mul L')
  refine ⟨G, H,
    (isNormalizedOn_iff _ _).mpr ⟨xMin, hxMin, hmin, by simp [G, strictSubmodularQuad_def, hF0]⟩,
    (isNormalizedOn_iff _ _).mpr ⟨xMin, hxMin, hmin, by simp [H, strictSubmodularQuad_def]⟩, ?_,
    (isStrictlySubmodularOn_strictSubmodularQuad (boxIcc xMin b) xMin).smul_pos hL'pos,
    fun x _ ↦ by simp [G, H]⟩
  refine isStrictlySubmodularOn_boxIcc_of_partialDeriv_lt hU hsub hGdiff
    fun x hx i j hij t ht hxt ↦ ?_
  rw [partialDeriv_add_smul (hFdiff.differentiableAt (hU.mem_nhds (hsub hx)))
      ((differentiable_strictSubmodularQuad xMin) x),
    partialDeriv_add_smul (hFdiff.differentiableAt (hU.mem_nhds (hsub hxt)))
      ((differentiable_strictSubmodularQuad xMin) (x + t • Pi.single j 1))]
  have hmul : L' * partialDeriv (strictSubmodularQuad xMin) i x -
      L' * partialDeriv (strictSubmodularQuad xMin) i (x + t • Pi.single j 1) = L' * t := by
    rw [← mul_sub, partialDeriv_strictSubmodularQuad_diff]
  have h1 := hLF' x hx i j hij t ht hxt; dsimp only [L'] at hmul; linarith

/-- **Smooth DS representability**: every normalized smooth function on `boxIcc a b` with a
one-sided cross-coordinate partial derivative bound is DS on `boxIcc a b`. -/
theorem lsmooth_ds_decomp {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hFdiff : DifferentiableOn ℝ F U)
    (hFnorm : IsNormalizedOn (boxIcc a b) F)
    (hLF : ∃ L_F ≥ 0, ∀ x ∈ boxIcc a b, ∀ i j : Fin n, i ≠ j → ∀ t : ℝ, 0 < t →
      x + t • Pi.single j 1 ∈ boxIcc a b →
      -L_F * t ≤ partialDeriv F i x - partialDeriv F i (x + t • Pi.single j 1)) :
    IsDSOn (boxIcc a b) F :=
  let ⟨G, H, hGn, hHn, hGs, hHs, heq⟩ := lsmooth_ds_decomp_strict hab hU hsub hFdiff hFnorm hLF
  (isDSOn_iff _ _).mpr ⟨G, H, hGn, hHn, hGs.isSubmodularOn, hHs.isSubmodularOn, heq⟩

/-- **Corollary (`DSFunctions.tex:79`)**: `ℓ₁`-Lipschitz gradient implies DS on `boxIcc a b`. -/
theorem lsmooth_ds_decomp_of_l1GradLipschitz {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hFdiff : DifferentiableOn ℝ F U)
    (hFnorm : IsNormalizedOn (boxIcc a b) F) {L_F : ℝ} (hLF0 : 0 ≤ L_F)
    (hlip : ∀ x ∈ boxIcc a b, ∀ y ∈ boxIcc a b, ∀ i : Fin n,
      |partialDeriv F i x - partialDeriv F i y| ≤ L_F * ∑ j, |x j - y j|) :
    IsDSOn (boxIcc a b) F := by
  refine lsmooth_ds_decomp hab hU hsub hFdiff hFnorm ⟨L_F, hLF0, fun x hx i j _ t ht hxt ↦ ?_⟩
  have h1 := hlip x hx (x + t • Pi.single j 1) hxt i
  have heq : ∀ k : Fin n, |x k - (x + (t • Pi.single j (1 : ℝ) : Fin n → ℝ)) k| =
      if k = j then t else 0 := fun k ↦ by
    by_cases hkj : k = j
    · rw [hkj]; simp [abs_of_pos ht]
    · simp [hkj]
  have hsum : ∑ k : Fin n, |x k - (x + (t • Pi.single j (1 : ℝ) : Fin n → ℝ)) k| = t := by
    rw [Finset.sum_congr rfl fun k _ ↦ heq k]; simp
  rw [hsum] at h1; linarith [(abs_le.mp h1).1]

/-- **Corollary (`DSFunctions.tex:81`)**: any normalized `C²` function on open `U ⊇ boxIcc a b`
is DS on `boxIcc a b`. -/
theorem c2_ds_decomp {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i)
    {F : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hsub : boxIcc a b ⊆ U) (hFC2 : ContDiffOn ℝ 2 F U)
    (hFnorm : IsNormalizedOn (boxIcc a b) F) : IsDSOn (boxIcc a b) F := by
  obtain ⟨hFdiff, hDF⟩ := contDiffOn_differentiableOn_partialDeriv hU hFC2
  have hK_ne : (boxIcc a b).Nonempty := ⟨a, (mem_boxIcc_iff a b a).mpr fun i ↦ ⟨le_rfl, hab i⟩⟩
  have hbound : ∀ i j : Fin n, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ boxIcc a b, |partialDeriv (partialDeriv F i) j x| ≤ M := fun i j ↦ by
    have hfd := (hDF i).continuousOn_fderiv_of_isOpen hU le_rfl
    have hcomp : ContinuousOn (fun x ↦ fderiv ℝ (partialDeriv F i) x (Pi.single j 1)) U := by
      convert! (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).continuous.comp_continuousOn
        hfd using 1
    have hcongr : ContinuousOn (partialDeriv (partialDeriv F i) j) U := hcomp.congr fun x hx ↦
      partialDeriv_eq_fderiv (((hDF i).differentiableOn (by decide)).differentiableAt
        (hU.mem_nhds hx)) j
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_boxIcc a b).exists_isMaxOn hK_ne
      (continuous_abs.comp_continuousOn (hcongr.mono hsub))
    exact ⟨|partialDeriv (partialDeriv F i) j x₀|, abs_nonneg _, fun x hx ↦ hx₀ hx⟩
  choose M hM0 hM using hbound
  let L_F : ℝ := ∑ i, ∑ j, M i j
  have hLF0 : 0 ≤ L_F := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM0 i j
  refine lsmooth_ds_decomp hab hU hsub hFdiff hFnorm ⟨L_F, hLF0, fun x hx i j _ t ht hxt ↦ ?_⟩
  let ψ : ℝ → ℝ := fun s ↦ partialDeriv F i (x + s • Pi.single j 1)
  have hψ : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt ψ (partialDeriv (partialDeriv F i) j (x + s • Pi.single j 1)) s :=
    fun s hs ↦ hasDerivAt_add_smul_single hU ((hDF i).differentiableOn (by decide)) x j s
      (hsub (add_smul_single_mem_boxIcc hx hs.1 hs.2 hxt))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ ht
    (fun s hs ↦ (hψ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hψ s (Set.Ioo_subset_Icc_self hs))
  have hc' := Set.Ioo_subset_Icc_self hc
  have hMij_le : M i j ≤ L_F :=
    (Finset.single_le_sum (fun j' _ ↦ hM0 i j') (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hM0 i' j') (Finset.mem_univ i))
  have hpos_bd : (ψ t - ψ 0) / (t - 0) ≤ L_F := by
    rw [← hslope]
    linarith [(abs_le.mp (hM i j _ (add_smul_single_mem_boxIcc hx hc'.1 hc'.2 hxt))).2]
  have hmul := mul_le_mul_of_nonneg_right hpos_bd ht.le
  rw [sub_zero, div_mul_cancel₀ _ ht.ne'] at hmul
  dsimp [ψ] at hmul; simp only [zero_smul, add_zero] at hmul; linarith

end Representability

end Papers.arxiv_2506_07952
