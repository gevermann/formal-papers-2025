module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "Descriptions of Cantor
   Sets: A Set-Theoretic Survey and Open Problems", arXiv:2506.13103,
   https://arxiv.org/abs/2506.13103, DOI: https://doi.org/10.69882/adba.chf.2026071. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13103.Representations

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort

/-!
# Strictly Separated Affine IFS Attractors as Nested Cantor Sets

This module formalizes the IFS-to-nested inclusion of Section 2.6 (`\label{2.6.HRPD}`, Equation
`\label{eq:hierarchy}`) of Mohsen Soltanifar, *Descriptions of Cantor Sets: A Set-Theoretic Survey
and Open Problems* (`arXiv:2506.13103`), under standard Lean axioms:

$$\text{Nested} \;\supseteq\; \text{IFS}.$$

## Main declarations

- `AffineIFS.IsStrictlySeparated.toNested`: every strictly separated affine IFS whose contractions
  have strictly positive contraction ratios generates a nested Cantor set.

## Source correspondence

- `preprintarticle.tex`:
  - Section 2.6:
    `AffineIFS.IsStrictlySeparated.toNested`.
-/

public section

namespace Papers.arxiv_2506_13103

open Set Filter Topology Metric

/-! ### Inclusion: Strictly Separated IFS → Nested -/

section IFSToNested

private lemma nat_div_lt_of_lt_mul {m a b : ℕ} (h : m < a * b) : m / a < b := by
  by_contra! hle
  have hmul : a * b ≤ a * (m / a) := Nat.mul_le_mul_left a hle
  have hdiv : a * (m / a) ≤ m := Nat.mul_div_le m a
  omega

private lemma apply_zero_injective {F : AffineIFS} (hsep : F.IsStrictlySeparated) :
    Function.Injective (fun i : Fin F.numMaps ↦ (F.maps i).apply 0) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  rcases hsep i j hne with h1 | h2
  · have hi : (F.maps i).apply 0 ≤ (F.maps i).apply 1 := by
      simp only [AffineContraction.apply_eq]
      linarith [(F.maps i).ratio_nonneg]
    linarith
  · have hj : (F.maps j).apply 0 ≤ (F.maps j).apply 1 := by
      simp only [AffineContraction.apply_eq]
      linarith [(F.maps j).ratio_nonneg]
    linarith

private noncomputable def sortOrderIso {F : AffineIFS} (hsep : F.IsStrictlySeparated) :
    Fin F.numMaps ≃o (Finset.univ.image fun i : Fin F.numMaps ↦ (F.maps i).apply 0) :=
  (Finset.univ.image fun i : Fin F.numMaps ↦ (F.maps i).apply 0).orderIsoOfFin
    (by rw [Finset.card_image_of_injective _ (apply_zero_injective hsep),
      Finset.card_univ, Fintype.card_fin])

private noncomputable def sortPermOfStrictlySeparated {F : AffineIFS}
    (hsep : F.IsStrictlySeparated) : Fin F.numMaps → Fin F.numMaps :=
  fun i ↦ Classical.choose (Finset.mem_image.mp (sortOrderIso hsep i).2)

private lemma sortPerm_apply_zero {F : AffineIFS} (hsep : F.IsStrictlySeparated)
    (i : Fin F.numMaps) :
    (F.maps (sortPermOfStrictlySeparated hsep i)).apply 0 = ((sortOrderIso hsep i : _) : ℝ) :=
  (Classical.choose_spec (Finset.mem_image.mp (sortOrderIso hsep i).2)).2

private lemma sortPerm_injective {F : AffineIFS} (hsep : F.IsStrictlySeparated) :
    Function.Injective (sortPermOfStrictlySeparated hsep) := by
  intro i j hij
  have heq : (F.maps (sortPermOfStrictlySeparated hsep i)).apply 0 =
      (F.maps (sortPermOfStrictlySeparated hsep j)).apply 0 := by rw [hij]
  rw [sortPerm_apply_zero, sortPerm_apply_zero] at heq
  exact (sortOrderIso hsep).injective (Subtype.ext heq)

private lemma sortPerm_surjective {F : AffineIFS} (hsep : F.IsStrictlySeparated) :
    Function.Surjective (sortPermOfStrictlySeparated hsep) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨sortPerm_injective hsep, rfl⟩).2

private lemma sortPerm_strictSeparated {F : AffineIFS} (hsep : F.IsStrictlySeparated)
    {i j : Fin F.numMaps} (hij : i < j) :
    (F.maps (sortPermOfStrictlySeparated hsep i)).apply 1 <
      (F.maps (sortPermOfStrictlySeparated hsep j)).apply 0 := by
  have h0lt : (F.maps (sortPermOfStrictlySeparated hsep i)).apply 0 <
      (F.maps (sortPermOfStrictlySeparated hsep j)).apply 0 := by
    rw [sortPerm_apply_zero, sortPerm_apply_zero]
    exact (sortOrderIso hsep).strictMono hij
  have hne : sortPermOfStrictlySeparated hsep i ≠ sortPermOfStrictlySeparated hsep j :=
    (sortPerm_injective hsep).ne hij.ne
  rcases hsep _ _ hne with h1 | h2
  · exact h1
  · have hj01 : (F.maps (sortPermOfStrictlySeparated hsep j)).apply 0 ≤
        (F.maps (sortPermOfStrictlySeparated hsep j)).apply 1 := by
      simp only [AffineContraction.apply_eq]
      linarith [(F.maps (sortPermOfStrictlySeparated hsep j)).ratio_nonneg]
    linarith

private noncomputable def sortedIFSEndpoints (F : AffineIFS)
    (σ : Fin F.numMaps → Fin F.numMaps) : ℕ → ℕ → ℝ × ℝ
  | 0, _ => (0, 1)
  | n + 1, k =>
      let K := F.numMaps
      let d : Fin K := ⟨(k / K ^ n) % K, Nat.mod_lt _ (by have := F.two_le_numMaps; omega)⟩
      let r := k % K ^ n
      let p := sortedIFSEndpoints F σ n r
      ((F.maps (σ d)).apply p.1, (F.maps (σ d)).apply p.2)

private lemma sortedIFSEndpoints_le (F : AffineIFS) (σ : Fin F.numMaps → Fin F.numMaps)
    (n k : ℕ) : (sortedIFSEndpoints F σ n k).1 ≤ (sortedIFSEndpoints F σ n k).2 := by
  induction n generalizing k with
  | zero => simp [sortedIFSEndpoints]
  | succ n ih =>
    dsimp only [sortedIFSEndpoints]
    let d : Fin F.numMaps :=
      ⟨(k / F.numMaps ^ n) % F.numMaps, Nat.mod_lt _ (by have := F.two_le_numMaps; omega)⟩
    have hih := ih (k % F.numMaps ^ n)
    simp only [AffineContraction.apply_eq]
    nlinarith [(F.maps (σ d)).ratio_nonneg]

private lemma sortedIFSEndpoints_mem_Icc (F : AffineIFS) (σ : Fin F.numMaps → Fin F.numMaps)
    (n k : ℕ) :
    Icc (sortedIFSEndpoints F σ n k).1 (sortedIFSEndpoints F σ n k).2 ⊆ Icc (0 : ℝ) 1 := by
  induction n generalizing k with
  | zero => simp [sortedIFSEndpoints]
  | succ n ih =>
    dsimp only [sortedIFSEndpoints]
    let d : Fin F.numMaps :=
      ⟨(k / F.numMaps ^ n) % F.numMaps, Nat.mod_lt _ (by have := F.two_le_numMaps; omega)⟩
    have hih := ih (k % F.numMaps ^ n)
    have hle := sortedIFSEndpoints_le F σ n (k % F.numMaps ^ n)
    have h0 := (F.maps (σ d)).mapsTo_Icc (hih (left_mem_Icc.mpr hle))
    have h1 := (F.maps (σ d)).mapsTo_Icc (hih (right_mem_Icc.mpr hle))
    intro x hx
    exact ⟨le_trans h0.1 hx.1, le_trans hx.2 h1.2⟩

private lemma sortedIFSEndpoints_strictOrder {F : AffineIFS} (hsep : F.IsStrictlySeparated)
    (hpos : ∀ k : Fin F.numMaps, 0 < (F.maps k).ratio) :
    ∀ (n j k : ℕ), j < k → k < F.numMaps ^ n →
      (sortedIFSEndpoints F (sortPermOfStrictlySeparated hsep) n j).2 <
        (sortedIFSEndpoints F (sortPermOfStrictlySeparated hsep) n k).1
  | 0, _, _, hjk, hk => by simp at hk; omega
  | n + 1, j, k, hjk, hk => by
    let K := F.numMaps
    let σ := sortPermOfStrictlySeparated hsep
    have hK : 2 ≤ K := F.two_le_numMaps
    have hKn_pos : 0 < K ^ n := Nat.pow_pos (by omega)
    have hk' : k < K ^ n * K := by
      rw [Nat.pow_succ] at hk
      exact hk
    have hj_div_lt : j / K ^ n < K := nat_div_lt_of_lt_mul (lt_trans hjk hk')
    have hk_div_lt : k / K ^ n < K := nat_div_lt_of_lt_mul hk'
    have hdiv_le : j / K ^ n ≤ k / K ^ n := Nat.div_le_div_right hjk.le
    dsimp only [sortedIFSEndpoints]
    let dj : Fin K := ⟨(j / K ^ n) % K, Nat.mod_lt _ (by omega)⟩
    let dk : Fin K := ⟨(k / K ^ n) % K, Nat.mod_lt _ (by omega)⟩
    rcases lt_or_eq_of_le hdiv_le with hdiv_lt | hdiv_eq
    · have hdj_eq : (j / K ^ n) % K = j / K ^ n := Nat.mod_eq_of_lt hj_div_lt
      have hdk_eq : (k / K ^ n) % K = k / K ^ n := Nat.mod_eq_of_lt hk_div_lt
      have hfin_lt : dj < dk :=
        Fin.lt_def.mpr (by dsimp only [dj, dk]; rw [hdj_eq, hdk_eq]; exact hdiv_lt)
      have hsep_jk := sortPerm_strictSeparated hsep hfin_lt
      have hj_le1 : (sortedIFSEndpoints F σ n (j % K ^ n)).2 ≤ 1 :=
        (sortedIFSEndpoints_mem_Icc F σ n (j % K ^ n)
          (right_mem_Icc.mpr (sortedIFSEndpoints_le F σ n (j % K ^ n)))).2
      have hk_ge0 : 0 ≤ (sortedIFSEndpoints F σ n (k % K ^ n)).1 :=
        (sortedIFSEndpoints_mem_Icc F σ n (k % K ^ n)
          (left_mem_Icc.mpr (sortedIFSEndpoints_le F σ n (k % K ^ n)))).1
      simp only [AffineContraction.apply_eq] at hsep_jk ⊢
      nlinarith [(F.maps (σ dj)).ratio_nonneg, (F.maps (σ dk)).ratio_nonneg]
    · have hmod_lt : j % K ^ n < k % K ^ n := by
        have hj_decomp : K ^ n * (j / K ^ n) + j % K ^ n = j := Nat.div_add_mod j (K ^ n)
        have hk_decomp : K ^ n * (k / K ^ n) + k % K ^ n = k := Nat.div_add_mod k (K ^ n)
        rw [hdiv_eq] at hj_decomp
        linarith
      have hih := sortedIFSEndpoints_strictOrder hsep hpos n (j % K ^ n) (k % K ^ n) hmod_lt
        (Nat.mod_lt k hKn_pos)
      have hd_eq : dj = dk := Fin.ext (by dsimp only [dj, dk]; rw [hdiv_eq])
      change (F.maps (σ dj)).apply (sortedIFSEndpoints F σ n (j % K ^ n)).2 <
        (F.maps (σ dk)).apply (sortedIFSEndpoints F σ n (k % K ^ n)).1
      rw [hd_eq]
      simp only [AffineContraction.apply_eq]
      nlinarith [hpos (σ dk)]

private lemma sortedIFSEndpoints_child_subset (F : AffineIFS)
    (σ : Fin F.numMaps → Fin F.numMaps) :
    ∀ (n k : ℕ), k < F.numMaps ^ (n + 1) →
      Icc (sortedIFSEndpoints F σ (n + 1) k).1 (sortedIFSEndpoints F σ (n + 1) k).2 ⊆
        Icc (sortedIFSEndpoints F σ n (k / F.numMaps)).1
          (sortedIFSEndpoints F σ n (k / F.numMaps)).2
  | 0, k, _ => by
    simpa [sortedIFSEndpoints] using sortedIFSEndpoints_mem_Icc F σ 1 k
  | n + 1, k, _ => by
    have hK : 2 ≤ F.numMaps := F.two_le_numMaps
    have hK_pos : 0 < F.numMaps := by omega
    have hdiv_eq : (k / F.numMaps) / F.numMaps ^ n = k / F.numMaps ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.pow_succ]
    have hmod_eq : (k / F.numMaps) % F.numMaps ^ n = (k % F.numMaps ^ (n + 1)) / F.numMaps := by
      have hk1 : k = F.numMaps ^ (n + 1) * (k / F.numMaps ^ (n + 1)) + k % F.numMaps ^ (n + 1) :=
        (Nat.div_add_mod k (F.numMaps ^ (n + 1))).symm
      have hr : k % F.numMaps ^ (n + 1) =
          F.numMaps * ((k % F.numMaps ^ (n + 1)) / F.numMaps) +
            (k % F.numMaps ^ (n + 1)) % F.numMaps :=
        (Nat.div_add_mod _ F.numMaps).symm
      have hpow : F.numMaps ^ (n + 1) = F.numMaps * F.numMaps ^ n := Nat.pow_succ'
      have hdiv_k : k / F.numMaps =
          F.numMaps ^ n * (k / F.numMaps ^ (n + 1)) + (k % F.numMaps ^ (n + 1)) / F.numMaps := by
        have h1 : k =
            F.numMaps * (F.numMaps ^ n * (k / F.numMaps ^ (n + 1)) +
              (k % F.numMaps ^ (n + 1)) / F.numMaps) +
              (k % F.numMaps ^ (n + 1)) % F.numMaps := by
          calc
            k = F.numMaps ^ (n + 1) * (k / F.numMaps ^ (n + 1)) +
                  k % F.numMaps ^ (n + 1) := hk1
            _ = (F.numMaps * F.numMaps ^ n) * (k / F.numMaps ^ (n + 1)) +
                  k % F.numMaps ^ (n + 1) := by
                congr 2
            _ = (F.numMaps * F.numMaps ^ n) * (k / F.numMaps ^ (n + 1)) +
                  (F.numMaps * ((k % F.numMaps ^ (n + 1)) / F.numMaps) +
                    (k % F.numMaps ^ (n + 1)) % F.numMaps) :=
                congrArg ((F.numMaps * F.numMaps ^ n) * (k / F.numMaps ^ (n + 1)) + ·) hr
            _ = F.numMaps * (F.numMaps ^ n * (k / F.numMaps ^ (n + 1)) +
                  (k % F.numMaps ^ (n + 1)) / F.numMaps) +
                  (k % F.numMaps ^ (n + 1)) % F.numMaps := by ring
        conv_lhs => rw [h1]
        rw [Nat.mul_add_div hK_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hK_pos), add_zero]
      rw [hdiv_k, Nat.mul_add_mod, Nat.mod_eq_of_lt]
      have hrem_lt : k % F.numMaps ^ (n + 1) < F.numMaps * F.numMaps ^ n := by
        rw [← Nat.pow_succ']
        exact Nat.mod_lt k (Nat.pow_pos hK_pos)
      exact nat_div_lt_of_lt_mul hrem_lt
    dsimp only [sortedIFSEndpoints]
    let d : Fin F.numMaps := ⟨(k / F.numMaps ^ (n + 1)) % F.numMaps, Nat.mod_lt _ hK_pos⟩
    have hd_fin :
        (⟨(k / F.numMaps / F.numMaps ^ n) % F.numMaps, Nat.mod_lt _ hK_pos⟩ : Fin F.numMaps) = d :=
      Fin.ext (by dsimp only [d]; rw [hdiv_eq])
    rw [hd_fin, hmod_eq]
    have hih := sortedIFSEndpoints_child_subset F σ n (k % F.numMaps ^ (n + 1))
      (Nat.mod_lt k (Nat.pow_pos hK_pos))
    have hle := sortedIFSEndpoints_le F σ (n + 1) (k % F.numMaps ^ (n + 1))
    have h1 := hih (left_mem_Icc.mpr hle)
    have h2 := hih (right_mem_Icc.mpr hle)
    dsimp only [sortedIFSEndpoints] at h1 h2
    intro x hx
    simp only [mem_Icc, AffineContraction.apply_eq] at hx h1 h2 ⊢
    have hr_nonneg := (F.maps (σ d)).ratio_nonneg
    refine ⟨?_, ?_⟩ <;> nlinarith

private lemma sortedIFSEndpoints_diam_le (F : AffineIFS) (σ : Fin F.numMaps → Fin F.numMaps) :
    ∀ (n k : ℕ),
      (sortedIFSEndpoints F σ n k).2 - (sortedIFSEndpoints F σ n k).1 ≤ F.maxRatio ^ n
  | 0, _ => by simp [sortedIFSEndpoints]
  | n + 1, k => by
    dsimp only [sortedIFSEndpoints]
    let d : Fin F.numMaps :=
      ⟨(k / F.numMaps ^ n) % F.numMaps, Nat.mod_lt _ (by have := F.two_le_numMaps; omega)⟩
    simp only [AffineContraction.apply_eq]
    have hih := sortedIFSEndpoints_diam_le F σ n (k % F.numMaps ^ n)
    have hle := sortedIFSEndpoints_le F σ n (k % F.numMaps ^ n)
    have hdiff_eq :
        ((F.maps (σ d)).ratio * (sortedIFSEndpoints F σ n (k % F.numMaps ^ n)).2 +
          (F.maps (σ d)).shift) -
        ((F.maps (σ d)).ratio * (sortedIFSEndpoints F σ n (k % F.numMaps ^ n)).1 +
          (F.maps (σ d)).shift) =
        (F.maps (σ d)).ratio *
          ((sortedIFSEndpoints F σ n (k % F.numMaps ^ n)).2 -
            (sortedIFSEndpoints F σ n (k % F.numMaps ^ n)).1) := by
      ring
    rw [hdiff_eq, pow_succ']
    exact mul_le_mul (F.le_maxRatio (σ d)) hih (sub_nonneg.mpr hle) F.maxRatio_nonneg

/-- Every strictly separated affine IFS whose contractions have strictly positive ratios
generates a nested Cantor set (`Section 2.6`). -/
theorem AffineIFS.IsStrictlySeparated.toNested {F : AffineIFS} (hsep : F.IsStrictlySeparated)
    (hpos : ∀ k : Fin F.numMaps, 0 < (F.maps k).ratio) :
    IsNestedCantorSet F.attractor := by
  let K := F.numMaps
  have hK : 2 ≤ K := F.two_le_numMaps
  have hK_pos : 0 < K := by omega
  let σ := sortPermOfStrictlySeparated hsep
  let D : NestedCantorData :=
    { s := fun n ↦ K ^ n
      s_zero := pow_zero K
      s_strictMono := fun _ _ hmn ↦ Nat.pow_lt_pow_right hK hmn
      left := fun n k ↦ (sortedIFSEndpoints F σ n k).1
      right := fun n k ↦ (sortedIFSEndpoints F σ n k).2
      left_zero := rfl
      right_zero := rfl
      le_endpoint := fun n k _ ↦ sortedIFSEndpoints_le F σ n k
      mem_Icc := fun n k _ ↦ sortedIFSEndpoints_mem_Icc F σ n k
      strictOrder := fun n j k hjk hk ↦ sortedIFSEndpoints_strictOrder hsep hpos n j k hjk hk
      child_subset_parent := fun n k hk ↦
        ⟨k / K, nat_div_lt_of_lt_mul (by rw [Nat.pow_succ'] at hk; exact hk),
          sortedIFSEndpoints_child_subset F σ n k hk⟩
      parent_has_child := fun n j hj ↦ by
        have hjk_lt : j * K < K ^ (n + 1) := by
          rw [Nat.pow_succ]
          exact Nat.mul_lt_mul_of_pos_right hj hK_pos
        have hdiv_j : (j * K) / F.numMaps = j := Nat.mul_div_cancel j hK_pos
        refine ⟨j * K, hjk_lt, ?_⟩
        have hsub := sortedIFSEndpoints_child_subset F σ n (j * K) hjk_lt
        rw [hdiv_j] at hsub
        exact hsub
      diam_tendsto := fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε F.maxRatio_lt_one
        refine ⟨N, fun n hn k _ ↦ ?_⟩
        calc
          (sortedIFSEndpoints F σ n k).2 - (sortedIFSEndpoints F σ n k).1
            ≤ F.maxRatio ^ n := sortedIFSEndpoints_diam_le F σ n k
          _ ≤ F.maxRatio ^ N := pow_le_pow_of_le_one F.maxRatio_nonneg F.maxRatio_lt_one.le hn
          _ < ε := hN }
  have hstage : ∀ n : ℕ, D.stageSet n = F.stageSet n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [D.stageSet_def, F.stageSet_succ, ← ih, F.hutchinson_def, D.stageSet_def]
      ext x
      simp only [Finset.mem_range, mem_iUnion, mem_image, exists_prop]
      constructor
      · rintro ⟨k, hk, hx⟩
        dsimp only [D] at hk hx
        let d : Fin K := ⟨(k / K ^ n) % K, Nat.mod_lt _ hK_pos⟩
        let r := k % K ^ n
        have hr_lt : r < K ^ n := Nat.mod_lt k (Nat.pow_pos hK_pos)
        dsimp only [sortedIFSEndpoints] at hx
        simp only [mem_Icc, AffineContraction.apply_eq] at hx
        have hratio_pos : 0 < (F.maps (σ d)).ratio := hpos (σ d)
        let y := (x - (F.maps (σ d)).shift) / (F.maps (σ d)).ratio
        refine ⟨σ d, y, ⟨r, hr_lt, ?_⟩, ?_⟩
        · dsimp only [D, y]
          rw [mem_Icc, le_div_iff₀ hratio_pos, div_le_iff₀ hratio_pos]
          refine ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · dsimp only [y]
          rw [AffineContraction.apply_eq, mul_div_cancel₀ _ hratio_pos.ne']
          ring
      · rintro ⟨i, y, ⟨r, hr_lt, hy⟩, rfl⟩
        dsimp only [D] at hy ⊢
        obtain ⟨d, rfl⟩ := sortPerm_surjective hsep i
        let k := d.1 * K ^ n + r
        have hk_lt : k < K ^ (n + 1) := by
          rw [Nat.pow_succ']
          have hd_bound : (d.1 + 1) * K ^ n ≤ K * K ^ n :=
            Nat.mul_le_mul_right (K ^ n) d.2
          have hlt_step : d.1 * K ^ n + r < (d.1 + 1) * K ^ n := by
            calc
              d.1 * K ^ n + r < d.1 * K ^ n + K ^ n := Nat.add_lt_add_left hr_lt _
              _ = (d.1 + 1) * K ^ n := by ring
          exact lt_of_lt_of_le hlt_step hd_bound
        refine ⟨k, hk_lt, ?_⟩
        have hk_div : (k / K ^ n) % K = d.1 := by
          have hdiv : k / K ^ n = d.1 := by
            dsimp only [k]
            rw [add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos hK_pos),
              Nat.div_eq_of_lt hr_lt, zero_add]
          rw [hdiv, Nat.mod_eq_of_lt d.2]
        have hk_mod : k % K ^ n = r := by
          dsimp only [k]
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
        dsimp only [sortedIFSEndpoints]
        have hd_fin : (⟨(k / K ^ n) % K, Nat.mod_lt _ hK_pos⟩ : Fin K) = d := Fin.ext hk_div
        rw [hd_fin, hk_mod]
        simp only [mem_Icc, AffineContraction.apply_eq] at hy ⊢
        have hr_nonneg := (F.maps (σ d)).ratio_nonneg
        refine ⟨?_, ?_⟩ <;> nlinarith
  rw [isNestedCantorSet_def]
  refine ⟨D, ?_⟩
  rw [D.limitSet_def, F.attractor_def]
  simp_rw [hstage]

end IFSToNested

end Papers.arxiv_2506_13103
