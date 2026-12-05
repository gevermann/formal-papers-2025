module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Shujun Zhao, "On a
   Conjecture About the Sum-Freedom of the Binary Multiplicative Inverse Function",
   arXiv:2504.21805, https://arxiv.org/abs/2504.21805. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21805.SmallCases
public import Papers.arxiv_2504_21805.TwoDimExtension

/-!
# Divisibility by 2, 3, or 5 and Subfield Lifting Bridges

This module formalizes Theorem 2.2 (`\label{T2.2}` in `main.tex`)
from Xiang-dong Hou and Shujun Zhao, *"On a Conjecture About the Sum-Freedom of the Binary
Multiplicative Inverse Function"* (`arXiv:2504.21805`), together with reusable subfield-lifting
bridges for `MainTheorem.lean`:

1. **Subfield zero-sum subspaces (`frobeniusPow_isZeroSumSubspace`,
   `mul_mem_zeroSumDimSet_of_dvd`)**: for $l \ge 2$ dividing $n \ge 1$, the subfield
   $E_l = \mathbb{F}_{2^l} \le \mathbb{F}_{2^n}$ is an $l$-dimensional zero-sum subspace with
   $\dim_{E_l}(E_l \cdot E_l) = 1$, producing all multiples of $l$ in $\{1, \dots, n - l\}$.
2. **Small-$E_l$-span extensions (`exists_zeroSumSubspace_span_le_of_dvd`,
   `mem_zeroSumDimSet_of_dvd_range`)**: combining `lemma_3_2`, `theorem_3_4`, and
   `theorem_2_3_frobeniusPow` to obtain $(t l + 2 + l')$-dimensional zero-sum subspaces whenever
   $1 \le l' \le l$, $4 l' + 7 \le n$, and $0 \le t \le n / l - 4$ (or $n / l - 3$ when $l' = 1$).
3. **Theorem 2.2 (`theorem_2_2`, `theorem_2_2_not_isSumFreeOrder`)**: if $2 \mid n$, $3 \mid n$, or
   $5 \mid n$, then $k \in \mathcal{K}_n$ (equivalently, $f_{\mathrm{inv}}$ is not $k$-th order
   sum-free on $\mathbb{F}_{2^n}$) for all $3 \le k \le n - 3$.

## Main declarations

* `Papers.arxiv_2504_21805.frobeniusPow_isZeroSumSubspace`
* `Papers.arxiv_2504_21805.mul_mem_zeroSumDimSet_of_dvd`
* `Papers.arxiv_2504_21805.exists_zeroSumSubspace_span_le_of_dvd`
* `Papers.arxiv_2504_21805.mem_zeroSumDimSet_of_dvd_range`
* `Papers.arxiv_2504_21805.theorem_2_2`
* `Papers.arxiv_2504_21805.theorem_2_2_not_isSumFreeOrder`

## Source correspondence

* `main.tex` (`arXiv:2504.21805`):
  * Section 2, Theorem 2.2: `theorem_2_2`, `theorem_2_2_not_isSumFreeOrder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_21805

/-! ### 1. Subfield Zero-Sum Subspaces and Small-Span Lifting Bridges -/

section LiftingBridges

/-- For $n \ge 1$ and $l \ge 2$ dividing $n$, the $l$-th Frobenius-power subfield
$E_l = \mathbb{F}_{2^l} \le \mathbb{F}_{2^n}$ is an $l$-dimensional zero-sum
$\mathbb{F}_2$-subspace whose $E_l$-span has $E_l$-dimension $1$. -/
theorem frobeniusPow_isZeroSumSubspace {n l : ℕ} (hn : 1 ≤ n) (hl : 2 ≤ l) (hln : l ∣ n) :
    let El := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l
    Module.finrank (ZMod 2) El.toSubmodule = l ∧
      FiniteField.IsZeroSumSubspace El.toSubmodule ∧
      Module.finrank El (Submodule.span El (El.toSubmodule : Set (GaloisField 2 n))) = 1 := by
  classical
  intro El
  have hn0 : n ≠ 0 := by omega
  have hK_dim : Module.finrank (ZMod 2) (GaloisField 2 n) = n := GaloisField.finrank 2 hn0
  have hEl_dim : Module.finrank (ZMod 2) El = l :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod 2) (L := GaloisField 2 n)
      (by rw [hK_dim]; exact hln)
  have hEl_sub_dim : Module.finrank (ZMod 2) El.toSubmodule = l := hEl_dim
  have hEl_zero : FiniteField.IsZeroSumSubspace El.toSubmodule := by
    let _ : Fintype El := Fintype.ofFinite El
    let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
    have htop := (FiniteField.isZeroSumSubspace_iff (⊤ : Submodule (ZMod 2) El)).mp
      (FiniteField.isZeroSumSubspace_top_of_finrank_ge_two (K := El) (by rw [hEl_dim]; exact hl))
    have htop_set : (Set.toFinite ((⊤ : Submodule (ZMod 2) El) : Set El)).toFinset =
        (Finset.univ : Finset El) := by
      ext x
      simp
    rw [htop_set] at htop
    rw [FiniteField.isZeroSumSubspace_iff]
    have himg : (Set.toFinite (El.toSubmodule : Set (GaloisField 2 n))).toFinset =
        (Finset.univ : Finset El).image (fun x : El ↦ (x : GaloisField 2 n)) := by
      ext y
      simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
    rw [himg, Finset.sum_image (fun x _ y _ h ↦ Subtype.ext h)]
    have hmap := congrArg El.subtype htop
    rw [map_zero, map_sum] at hmap
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hmap
    exact (map_inv₀ El.subtype x).symm
  have hs : Module.finrank El (Submodule.span El (El.toSubmodule : Set (GaloisField 2 n))) = 1 := by
    have hsp :
        Submodule.span El (El.toSubmodule : Set (GaloisField 2 n)) =
          Submodule.span El {(1 : GaloisField 2 n)} := by
      refine le_antisymm ?_
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span El.one_mem)))
      refine Submodule.span_le.mpr fun y hy ↦ ?_
      have hyEl : y ∈ El := hy
      exact Submodule.mem_span_singleton.mpr ⟨⟨y, hyEl⟩, by rw [Algebra.smul_def, mul_one]; rfl⟩
    rw [hsp, finrank_span_singleton one_ne_zero]
  exact ⟨hEl_sub_dim, hEl_zero, hs⟩

/-- If $n \ge 1$, $l \ge 2$, $l \mid n$, and $k$ is a nonzero multiple of $l$ with $k \le n - l$,
then $k \in \mathcal{K}_n$. -/
theorem mul_mem_zeroSumDimSet_of_dvd {n l k : ℕ} (hn : 1 ≤ n) (hl : 2 ≤ l) (hln : l ∣ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - l) (hlk : l ∣ k) :
    k ∈ zeroSumDimSet n := by
  obtain ⟨m, rfl⟩ := hlk
  have hm1 : 1 ≤ m := by
    by_contra! hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    omega
  set t := m - 1
  have hm_eq : m = t + 1 := (Nat.sub_add_cancel hm1).symm
  obtain ⟨hEl_dim, hEl_zero, hEl_span⟩ := frobeniusPow_isZeroSumSubspace hn hl hln
  have ht_le : t ≤ n / l - Module.finrank
      (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l)
      (Submodule.span (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l)
        ((IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l).toSubmodule :
          Set (GaloisField 2 n))) := by
    rw [hEl_span]
    have hmul : l * (m + 1) ≤ n := by
      rw [mul_add, mul_one]
      omega
    have hle_div : m + 1 ≤ n / l := by
      rw [← Nat.mul_le_mul_left_iff (by omega : 0 < l), Nat.mul_div_cancel' hln]
      exact hmul
    omega
  obtain ⟨Ft, hFt_dim, hFt_zero, _⟩ := theorem_2_3_frobeniusPow hn hl hln
    (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l).toSubmodule
    hEl_dim hEl_zero ht_le
  have hdim_eq : t * l + l = l * m := by
    rw [hm_eq]
    ring
  rw [hdim_eq] at hFt_dim
  exact (mem_zeroSumDimSet_iff_exists_isZeroSumSubspace n (l * m)).mpr
    ⟨hk1, by omega, Ft, hFt_dim, hFt_zero⟩

/-- For $l \ge 1$ dividing $n$, $1 \le l' \le l$, and $n \ge 4 l' + 7$, there exists a
$(2 + l')$-dimensional zero-sum $\mathbb{F}_2$-subspace $F \le \mathbb{F}_{2^n}$ whose
$\mathbb{F}_{2^l}$-span has $\mathbb{F}_{2^l}$-dimension at most $3$ (when $l' = 1$) or $4$
(when $l' \ge 2$). -/
theorem exists_zeroSumSubspace_span_le_of_dvd {n l l' : ℕ} (hln : l ∣ n)
    (hl'1 : 1 ≤ l') (hl'l : l' ≤ l) (hn_ge : 4 * l' + 7 ≤ n) :
    let El := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l
    ∃ F : Submodule (ZMod 2) (GaloisField 2 n),
      Module.finrank (ZMod 2) F = 2 + l' ∧
        FiniteField.IsZeroSumSubspace F ∧
        Module.finrank El (Submodule.span El (F : Set (GaloisField 2 n))) ≤
          if l' = 1 then 3 else 4 := by
  classical
  intro El
  have hn0 : n ≠ 0 := by omega
  have hK_dim : Module.finrank (ZMod 2) (GaloisField 2 n) = n := GaloisField.finrank 2 hn0
  have hEl_dim : Module.finrank (ZMod 2) El = l :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := ZMod 2) (L := GaloisField 2 n)
      (by rw [hK_dim]; exact hln)
  rcases eq_or_lt_of_le hl'1 with rfl | hl'2
  · rw [ite_eq_left rfl]
    let u : Fin 1 → GaloisField 2 n := fun _ ↦ 1
    have hu_li : LinearIndependent (ZMod 2) u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      have h0 : c 0 • (1 : GaloisField 2 n) = 0 := by simpa [u] using hc
      by_contra hne
      have hc1 : c 0 = 1 := by
        generalize c 0 = a at hne
        fin_cases a
        · exact False.elim (hne rfl)
        · rfl
      rw [hc1, one_smul] at h0
      exact one_ne_zero h0
    have hu_dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range u)) = 1 := by
      rw [finrank_span_eq_card hu_li, Fintype.card_fin]
    have hu_nz : ¬ FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range u)) :=
      FiniteField.not_isZeroSumSubspace_of_finrank_eq_one hu_dim
    obtain ⟨y, hyu_li, hyu_zero⟩ :=
      theorem_3_4 le_rfl (by rw [hK_dim]; omega) hu_li hu_nz
    let F : Submodule (ZMod 2) (GaloisField 2 n) :=
      Submodule.span (ZMod 2) (Set.range (Fin.append y u))
    have hF_dim : Module.finrank (ZMod 2) F = 2 + 1 := by
      rw [finrank_span_eq_card hyu_li, Fintype.card_fin]
    have hF_le :
        Submodule.span El (F : Set (GaloisField 2 n)) ≤
          Submodule.span El (Set.range (Fin.append y u)) := by
      refine Submodule.span_le.mpr fun z hz ↦ ?_
      change z ∈ F at hz
      induction hz using Submodule.span_induction with
      | mem z hz => exact Submodule.subset_span hz
      | zero => exact Submodule.zero_mem _
      | add z₁ z₂ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
      | smul c z _ hz =>
        have hsm : (algebraMap (ZMod 2) El c) • z = c • z :=
          IsScalarTower.algebraMap_smul El c z
        rw [← hsm]
        exact Submodule.smul_mem _ _ hz
    have hspan_le : Module.finrank El (Submodule.span El (F : Set (GaloisField 2 n))) ≤ 3 := by
      refine (Submodule.finrank_mono hF_le).trans ?_
      exact (finrank_range_le_card (Fin.append y u)).trans (by simp)
    exact ⟨F, hF_dim, hyu_zero, hspan_le⟩
  · have hl'_ne : l' ≠ 1 := by omega
    rw [ite_eq_right hl'_ne]
    let bEl : Module.Basis (Fin l) (ZMod 2) El := Module.finBasisOfFinrankEq (ZMod 2) El hEl_dim
    let u₀ : Fin (l' - 1) → GaloisField 2 n := fun i ↦ (bEl ⟨(i : ℕ), by omega⟩ : GaloisField 2 n)
    have hu₀_li : LinearIndependent (ZMod 2) u₀ := by
      have hidx_inj : Function.Injective (fun i : Fin (l' - 1) ↦ (⟨(i : ℕ), by omega⟩ : Fin l)) :=
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
      have hsub_li : LinearIndependent (ZMod 2)
          (fun i : Fin (l' - 1) ↦ bEl ⟨(i : ℕ), by omega⟩) :=
        bEl.linearIndependent.comp _ hidx_inj
      exact hsub_li.map' (El.toSubmodule.subtype) (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
    obtain ⟨x, hx_li, hx_nz⟩ := lemma_3_2 (by rw [hK_dim]; omega) hu₀_li
    let eAdd : Fin l' ≃ Fin ((l' - 1) + 1) := finCongr (by omega)
    let u : Fin l' → GaloisField 2 n := Fin.cons x u₀ ∘ eAdd
    have hu_li : LinearIndependent (ZMod 2) u := (linearIndependent_equiv eAdd).mpr hx_li
    have hu_range : Set.range u = Set.range (Fin.cons x u₀) := eAdd.surjective.range_comp _
    have hu_nz : ¬ FiniteField.IsZeroSumSubspace (Submodule.span (ZMod 2) (Set.range u)) := by
      rw [hu_range]
      exact hx_nz
    obtain ⟨y, hyu_li, hyu_zero⟩ :=
      theorem_3_4 hl'1 (by rw [hK_dim]; omega) hu_li hu_nz
    let F : Submodule (ZMod 2) (GaloisField 2 n) :=
      Submodule.span (ZMod 2) (Set.range (Fin.append y u))
    have hF_dim : Module.finrank (ZMod 2) F = 2 + l' := by
      rw [finrank_span_eq_card hyu_li, Fintype.card_fin]
    let g : Fin 4 → GaloisField 2 n := ![y 0, y 1, x, 1]
    have hmem_g : ∀ i : Fin (2 + l'), Fin.append y u i ∈ Submodule.span El (Set.range g) :=
      Fin.addCases
        (fun j : Fin 2 ↦ by
          rw [Fin.append_left]
          fin_cases j
          · exact Submodule.subset_span ⟨0, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩)
        (fun r : Fin l' ↦ by
          rw [Fin.append_right]
          dsimp only [u]
          rw [Function.comp_apply]
          refine Fin.cases ?_ (fun j : Fin (l' - 1) ↦ ?_) (eAdd r)
          · rw [Fin.cons_zero]
            exact Submodule.subset_span ⟨2, rfl⟩
          · rw [Fin.cons_succ]
            have h1_mem : (1 : GaloisField 2 n) ∈ Submodule.span El (Set.range g) :=
              Submodule.subset_span ⟨3, rfl⟩
            have hsmul : (bEl ⟨(j : ℕ), by omega⟩ : El) • (1 : GaloisField 2 n) = u₀ j := by
              rw [Algebra.smul_def, mul_one]
              rfl
            rw [← hsmul]
            exact Submodule.smul_mem _ _ h1_mem)
    have hF_le :
        Submodule.span El (F : Set (GaloisField 2 n)) ≤ Submodule.span El (Set.range g) := by
      refine Submodule.span_le.mpr fun z hz ↦ ?_
      change z ∈ F at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact hmem_g i
      | zero => exact Submodule.zero_mem _
      | add z₁ z₂ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
      | smul c z _ hz =>
        have hsm : (algebraMap (ZMod 2) El c) • z = c • z :=
          IsScalarTower.algebraMap_smul El c z
        rw [← hsm]
        exact Submodule.smul_mem _ _ hz
    have hspan_le : Module.finrank El (Submodule.span El (F : Set (GaloisField 2 n))) ≤ 4 := by
      refine (Submodule.finrank_mono hF_le).trans ?_
      exact (finrank_range_le_card g).trans (by simp)
    exact ⟨F, hF_dim, hyu_zero, hspan_le⟩

/-- Combined `theorem_2_3_frobeniusPow` and `exists_zeroSumSubspace_span_le_of_dvd` membership in
$\mathcal{K}_n$: under the hypotheses of `exists_zeroSumSubspace_span_le_of_dvd`, every
$t l + (2 + l') \le n - 1$ with $t \le n / l - (\text{if } l' = 1 \text{ then } 3 \text{ else } 4)$
belongs to $\mathcal{K}_n$. -/
theorem mem_zeroSumDimSet_of_dvd_range {n l l' t : ℕ} (hl : 2 ≤ l) (hln : l ∣ n)
    (hl'1 : 1 ≤ l') (hl'l : l' ≤ l) (hn_ge : 4 * l' + 7 ≤ n)
    (ht : t ≤ n / l - if l' = 1 then 3 else 4) (hhi : t * l + (2 + l') ≤ n - 1) :
    t * l + (2 + l') ∈ zeroSumDimSet n := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨F, hF_dim, hF_zero, hs_le⟩ :=
    exists_zeroSumSubspace_span_le_of_dvd hln hl'1 hl'l hn_ge
  have ht' : t ≤ n / l - Module.finrank
      (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l)
      (Submodule.span (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) l)
        (F : Set (GaloisField 2 n))) := by
    omega
  obtain ⟨Ft, hFt_dim, hFt_zero, _⟩ :=
    theorem_2_3_frobeniusPow hn1 hl hln F hF_dim hF_zero ht'
  exact (mem_zeroSumDimSet_iff_exists_isZeroSumSubspace n (t * l + (2 + l'))).mpr
    ⟨by omega, hhi, Ft, hFt_dim, hFt_zero⟩

end LiftingBridges

/-! ### 2. Divisibility by 2, 3, or 5 (Theorem 2.2) -/

section Theorem22

private theorem theorem_2_2_two {n k : ℕ} (h2 : 2 ∣ n) (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    k ∈ zeroSumDimSet n := by
  have hn6 : 6 ≤ n := by omega
  by_cases heven : k % 2 = 0
  · exact mul_mem_zeroSumDimSet_of_dvd (by omega) le_rfl h2 (by omega) (by omega)
      (Nat.dvd_of_mod_eq_zero heven)
  · have hodd : k % 2 = 1 := by omega
    by_cases hn12 : 12 ≤ n
    · set t := (k - 3) / 2
      have hkt : t * 2 + (2 + 1) = k := by omega
      have ht : t ≤ n / 2 - if (1 : ℕ) = 1 then 3 else 4 := by
        rw [ite_eq_left rfl]
        omega
      rw [← hkt]
      exact mem_zeroSumDimSet_of_dvd_range le_rfl h2 le_rfl (by decide) (by omega) ht (by omega)
    · have hn_cases : n = 6 ∨ n = 8 ∨ n = 10 := by omega
      rcases hn_cases with rfl | rfl | rfl
      · have hk_eq : k = 3 := by omega
        subst hk_eq
        exact mul_mem_zeroSumDimSet_of_dvd (by omega) (by decide) (by decide : 3 ∣ 6)
          (by decide) (by decide) (by decide)
      · have hk_cases : k = 3 ∨ k = 5 := by omega
        rcases hk_cases with rfl | rfl
        · exact mem_zeroSumDimSet_eight_three
        · exact (theorem_2_1 8 5).mpr mem_zeroSumDimSet_eight_three
      · have hk_cases : k = 3 ∨ k = 5 ∨ k = 7 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · exact mem_zeroSumDimSet_ten_three
        · exact mul_mem_zeroSumDimSet_of_dvd (by omega) (by decide) (by decide : 5 ∣ 10)
            (by decide) (by decide) (by decide)
        · exact (theorem_2_1 10 7).mpr mem_zeroSumDimSet_ten_three

private theorem theorem_2_2_three {n k : ℕ} (h3 : 3 ∣ n) (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    k ∈ zeroSumDimSet n := by
  have hn6 : 6 ≤ n := by omega
  by_cases h2 : 2 ∣ n
  · exact theorem_2_2_two h2 hk3 hkn
  · by_cases hmod0 : k % 3 = 0
    · exact mul_mem_zeroSumDimSet_of_dvd (by omega) (by decide) h3 (by omega) (by omega)
        (Nat.dvd_of_mod_eq_zero hmod0)
    · by_cases hn21 : 21 ≤ n
      · suffices h_half : ∀ m : ℕ, 3 ≤ m → m ≤ n / 2 → m ∈ zeroSumDimSet n by
          rcases le_or_gt k (n / 2) with hkle | hkgt
          · exact h_half k hk3 hkle
          · exact (theorem_2_1 n k).mpr (h_half (n - k) (by omega) (by omega))
        intro m hm3 hm_half
        by_cases hm0 : m % 3 = 0
        · exact mul_mem_zeroSumDimSet_of_dvd (by omega) (by decide) h3 (by omega) (by omega)
            (Nat.dvd_of_mod_eq_zero hm0)
        · set l' := (m - 3) % 3 + 1
          set t := (m - 3) / 3
          have hmt : t * 3 + (2 + l') = m := by omega
          have ht : t ≤ n / 3 - if l' = 1 then 3 else 4 := by
            have h4le : (if l' = 1 then 3 else 4) ≤ 4 := by split_ifs <;> omega
            have hn_div : (n / 3 - 4) * 3 = n - 12 := by
              rw [Nat.sub_mul, Nat.div_mul_cancel h3]
            have ht3 : t * 3 ≤ n - 12 := by omega
            have ht_le4 : t ≤ n / 3 - 4 := by
              by_contra! hgt
              have : (n / 3 - 4 + 1) * 3 ≤ t * 3 := Nat.mul_le_mul_right 3 hgt
              omega
            omega
          rw [← hmt]
          exact mem_zeroSumDimSet_of_dvd_range (by decide) h3 (by omega) (by omega) (by omega) ht
            (by omega)
      · have hn_cases : n = 9 ∨ n = 15 := by omega
        rcases hn_cases with rfl | rfl
        · have hk_cases : k = 4 ∨ k = 5 := by omega
          rcases hk_cases with rfl | rfl
          · exact mem_zeroSumDimSet_nine_four
          · exact (theorem_2_1 9 5).mpr mem_zeroSumDimSet_nine_four
        · have hk_cases : k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 8 ∨ k = 10 ∨ k = 11 := by omega
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
          · exact mem_zeroSumDimSet_of_dvd_range (t := 0) (by decide) (by decide : 3 ∣ 15)
              (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (by decide) (by decide) (by decide)
          · exact mul_mem_zeroSumDimSet_of_dvd (by omega) (by decide) (by decide : 5 ∣ 15)
              (by decide) (by decide) (by decide)
          · exact mem_zeroSumDimSet_of_dvd_range (t := 1) (by decide) (by decide : 3 ∣ 15)
              (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (by decide) (by decide) (by decide)
          · exact (theorem_2_1 15 8).mpr (mem_zeroSumDimSet_of_dvd_range (t := 1) (by decide)
              (by decide : 3 ∣ 15) (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (by decide) (by decide)
              (by decide))
          · exact mul_mem_zeroSumDimSet_of_dvd (by omega) (by decide) (by decide : 5 ∣ 15)
              (by decide) (by decide) (by decide)
          · exact (theorem_2_1 15 11).mpr (mem_zeroSumDimSet_of_dvd_range (t := 0) (by decide)
              (by decide : 3 ∣ 15) (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (by decide) (by decide)
              (by decide))

private theorem theorem_2_2_five {n k : ℕ} (h5 : 5 ∣ n) (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    k ∈ zeroSumDimSet n := by
  have hn6 : 6 ≤ n := by omega
  by_cases h2 : 2 ∣ n
  · exact theorem_2_2_two h2 hk3 hkn
  by_cases h3 : 3 ∣ n
  · exact theorem_2_2_three h3 hk3 hkn
  by_cases hmod0 : k % 5 = 0
  · exact mul_mem_zeroSumDimSet_of_dvd (by omega) (by decide) h5 (by omega) (by omega)
      (Nat.dvd_of_mod_eq_zero hmod0)
  · by_cases hn35 : 35 ≤ n
    · suffices h_half : ∀ m : ℕ, 3 ≤ m → m ≤ n / 2 → m ∈ zeroSumDimSet n by
        rcases le_or_gt k (n / 2) with hkle | hkgt
        · exact h_half k hk3 hkle
        · exact (theorem_2_1 n k).mpr (h_half (n - k) (by omega) (by omega))
      intro m hm3 hm_half
      set l' := (m - 3) % 5 + 1
      set t := (m - 3) / 5
      have hmt : t * 5 + (2 + l') = m := by omega
      have ht : t ≤ n / 5 - if l' = 1 then 3 else 4 := by
        have h4le : (if l' = 1 then 3 else 4) ≤ 4 := by split_ifs <;> omega
        have hn_div : (n / 5 - 4) * 5 = n - 20 := by
          rw [Nat.sub_mul, Nat.div_mul_cancel h5]
        have ht5 : t * 5 ≤ n - 20 := by omega
        have ht_le4 : t ≤ n / 5 - 4 := by
          by_contra! hgt
          have : (n / 5 - 4 + 1) * 5 ≤ t * 5 := Nat.mul_le_mul_right 5 hgt
          omega
        omega
      rw [← hmt]
      exact mem_zeroSumDimSet_of_dvd_range (by decide) h5 (by omega) (by omega) (by omega) ht
        (by omega)
    · have hn_eq : n = 25 := by omega
      subst hn_eq
      suffices h_half : ∀ m : ℕ, 3 ≤ m → m ≤ 12 → m ∈ zeroSumDimSet 25 by
        rcases le_or_gt k 12 with hkle | hkgt
        · exact h_half k hk3 hkle
        · exact (theorem_2_1 25 k).mpr (h_half (25 - k) (by omega) (by omega))
      intro m hm3 hm12
      interval_cases m
      · exact mem_zeroSumDimSet_of_dvd_range (t := 0) (by decide) (by decide : 5 ∣ 25)
          (by decide : 1 ≤ 1) (by decide : 1 ≤ 5) (by decide) (by decide) (by decide)
      · exact mem_zeroSumDimSet_of_dvd_range (t := 0) (by decide) (by decide : 5 ∣ 25)
          (by decide : 1 ≤ 2) (by decide : 2 ≤ 5) (by decide) (by decide) (by decide)
      · exact mul_mem_zeroSumDimSet_of_dvd (by omega) (by decide) (by decide : 5 ∣ 25)
          (by decide) (by decide) (by decide)
      · exact mem_zeroSumDimSet_of_dvd_range (t := 0) (by decide) (by decide : 5 ∣ 25)
          (by decide : 1 ≤ 4) (by decide : 4 ≤ 5) (by decide) (by decide) (by decide)
      · exact mem_zeroSumDimSet_twentyFive_seven
      · exact mem_zeroSumDimSet_of_dvd_range (t := 1) (by decide) (by decide : 5 ∣ 25)
          (by decide : 1 ≤ 1) (by decide : 1 ≤ 5) (by decide) (by decide) (by decide)
      · exact mem_zeroSumDimSet_of_dvd_range (t := 1) (by decide) (by decide : 5 ∣ 25)
          (by decide : 1 ≤ 2) (by decide : 2 ≤ 5) (by decide) (by decide) (by decide)
      · exact mul_mem_zeroSumDimSet_of_dvd (by omega) (by decide) (by decide : 5 ∣ 25)
          (by decide) (by decide) (by decide)
      · exact mem_zeroSumDimSet_of_dvd_range (t := 1) (by decide) (by decide : 5 ∣ 25)
          (by decide : 1 ≤ 4) (by decide : 4 ≤ 5) (by decide) (by decide) (by decide)
      · exact (theorem_2_1 25 12).mpr (mem_zeroSumDimSet_of_dvd_range (t := 2) (by decide)
          (by decide : 5 ∣ 25) (by decide : 1 ≤ 1) (by decide : 1 ≤ 5) (by decide) (by decide)
          (by decide))

/-- **Theorem 2.2**: if $n$ is divisible by $2$, $3$, or $5$, then
$k \in \mathcal{K}_n$ for every $3 \le k \le n - 3$. -/
theorem theorem_2_2 {n : ℕ} (hdvd : 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    k ∈ zeroSumDimSet n := by
  rcases hdvd with h2 | h3 | h5
  · exact theorem_2_2_two h2 hk3 hkn
  · exact theorem_2_2_three h3 hk3 hkn
  · exact theorem_2_2_five h5 hk3 hkn

/-- Sum-free formulation of Theorem 2.2: if $2 \mid n$, $3 \mid n$, or $5 \mid n$, then
$f_{\mathrm{inv}}$ is not $k$-th order sum-free on $\mathbb{F}_{2^n}$ for any $3 \le k \le n - 3$.
-/
theorem theorem_2_2_not_isSumFreeOrder {n : ℕ} (hdvd : 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    ¬ FiniteField.IsSumFreeOrder (binInv (GaloisField 2 n)) k :=
  ((mem_zeroSumDimSet n k).mp (theorem_2_2 hdvd hk3 hkn)).2.2

end Theorem22

end Papers.arxiv_2504_21805
