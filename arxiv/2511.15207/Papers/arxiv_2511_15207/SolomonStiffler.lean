module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import PaperLib.InformationTheory.Coding.ProjectiveMultiset
public import Papers.arxiv_2511_15207.SpectralSubcode

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.Polynomial.IrreducibleRing

/-!
# Solomon–Stiffler Griesmer Linear Codes

General construction and Griesmer-bound evaluation for Solomon–Stiffler punctured Simplex linear
codes over finite fields (`arXiv:2511.15207v1`):

* `griesmerBound_solomonStiffler_eq`: exact evaluation of `TauCeti.griesmerBound` at
  Solomon–Stiffler parameters.
* `griesmerBound_solomonStiffler_lt_succ`: strict step monotonicity of `TauCeti.griesmerBound`.
* `exists_solomonStiffler_linearCode`: general construction of `[s N_k - ∑ N_{k_i}, k,
  s q^{k-1} - ∑ q^{k_i - 1}]_q` Griesmer linear codes via projective multisets and pairwise
  coprime irreducible polynomials.
* `witness_solomonStiffler_linearCode_zmod_two`: concrete `[12, 4, 6]_2` Griesmer code witness.

## Source correspondence

* Section V.A of `arXiv:2511.15207v1` (`\label{SS_Code}`, lines 1587–1592): Solomon–Stiffler
  punctured Simplex Griesmer codes.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15207

open Finset Polynomial

section SolomonStifflerConstruction

private lemma geom_sum_lt_pow {q : ℕ} (hq : 2 ≤ q) (r : ℕ) :
    ∑ m ∈ Finset.range r, q ^ m < q ^ r := by
  have hmul : (q - 1) * (∑ m ∈ Finset.range r, q ^ m) + 1 = q ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((q - 1) * q ^ r) 1, ← add_assoc, ih,
        pow_succ']
      have h1 : 1 ≤ q := by omega
      calc
        q ^ r + (q - 1) * q ^ r = (1 + (q - 1)) * q ^ r := by ring
        _ = q * q ^ r := by rw [Nat.add_sub_cancel' h1]
  have hle : ∑ m ∈ Finset.range r, q ^ m ≤ (q - 1) * ∑ m ∈ Finset.range r, q ^ m :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

private lemma sum_image_pow_lt_of_injOn {α : Type*} {q r : ℕ} (hq : 2 ≤ q)
    (s : Finset α) (f : α → ℕ) (hf_lt : ∀ a ∈ s, f a < r) (hf_inj : Set.InjOn f s) :
    ∑ a ∈ s, q ^ f a < q ^ r := by
  rw [← Finset.sum_image (fun a ha b hb h ↦ hf_inj ha hb h)]
  have hsub : s.image f ⊆ Finset.range r := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
    exact Finset.mem_range.mpr (hf_lt a ha)
  exact (Finset.sum_le_sum_of_subset hsub).trans_lt (geom_sum_lt_pow hq r)

private lemma strictAnti_nat_injOn {t : ℕ} {ks : Fin t → ℕ}
    (hks_pos : ∀ i : Fin t, 1 ≤ ks i) (hks_anti : StrictAnti ks) (s : Finset (Fin t))
    (d : ℕ) (g : Fin t → ℕ) (hg : ∀ i ∈ s, g i + d = ks i - 1) :
    Set.InjOn g s := by
  intro a ha b hb hab
  by_contra hne
  have hka : g a + d = ks a - 1 := hg a ha
  have hkb : g b + d = ks b - 1 := hg b hb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' := hks_anti hlt
    have h1 := hks_pos b
    omega
  · have hgt' := hks_anti hgt
    have h1 := hks_pos a
    omega

private lemma strictMono_val_le {m : ℕ} (f : Fin m → ℕ) (hf : StrictMono f) :
    ∀ r : Fin m, r.1 ≤ f r := by
  intro ⟨r, hr⟩
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have h1 : r ≤ f ⟨r, Nat.lt_of_succ_lt hr⟩ := ih (Nat.lt_of_succ_lt hr)
    have h2 : f ⟨r, Nat.lt_of_succ_lt hr⟩ < f ⟨r + 1, hr⟩ :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
    dsimp only at h2 ⊢
    omega

/-- **Griesmer bound evaluation for Solomon–Stiffler parameters**: for `2 ≤ q`, `1 ≤ k`, `1 ≤ s`,
and strictly decreasing `ks : Fin t → ℕ` with `1 ≤ ks i < k`, the Griesmer bound function
`griesmerBound q k d` at `d = s * q ^ (k - 1) - ∑ i, q ^ (ks i - 1)` equals
`s * (∑ i ∈ Finset.range k, q ^ i) - ∑ i, (∑ j ∈ Finset.range (ks i), q ^ j)`. -/
theorem griesmerBound_solomonStiffler_eq {q k t s : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (ks : Fin t → ℕ) (hks_pos : ∀ i : Fin t, 1 ≤ ks i) (hks_anti : StrictAnti ks)
    (hks_lt : ∀ i : Fin t, ks i < k) :
    let N : ℕ → ℕ := fun m ↦ ∑ i ∈ Finset.range m, q ^ i
    let n := s * N k - ∑ i : Fin t, N (ks i)
    let d := s * q ^ (k - 1) - ∑ i : Fin t, q ^ (ks i - 1)
    TauCeti.griesmerBound q k d = n := by
  intro N n d
  have hq_pos : 0 < q := by omega
  have hd_sub_lt : ∑ i : Fin t, q ^ (ks i - 1) < q ^ (k - 1) := by
    refine sum_image_pow_lt_of_injOn hq Finset.univ (fun i ↦ ks i - 1) (fun i _ ↦ ?_) ?_
    · have := hks_pos i; have := hks_lt i; omega
    · exact strictAnti_nat_injOn hks_pos hks_anti Finset.univ 0 _ fun _ _ ↦ rfl
  let A : ℕ → Finset (Fin t) := fun j ↦ Finset.univ.filter fun i : Fin t ↦ j ≤ ks i - 1
  let B : ℕ → Finset (Fin t) := fun j ↦ Finset.univ.filter fun i : Fin t ↦ ¬ (j ≤ ks i - 1)
  let U : ℕ → ℕ := fun j ↦ s * q ^ (k - 1 - j)
  let T₁ : ℕ → ℕ := fun j ↦ ∑ i ∈ A j, q ^ (ks i - 1 - j)
  let M : ℕ → ℕ := fun j ↦ U j - T₁ j
  let R : ℕ → ℕ := fun j ↦ ∑ i ∈ B j, q ^ (ks i - 1)
  have hT₁_lt : ∀ j ∈ Finset.range k, T₁ j < q ^ (k - 1 - j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine sum_image_pow_lt_of_injOn hq (A j) (fun i ↦ ks i - 1 - j) (fun i hi ↦ ?_) ?_
    · have hle : j ≤ ks i - 1 := (Finset.mem_filter.mp hi).2
      have h1 : 1 ≤ ks i := hks_pos i
      have hlt : ks i < k := hks_lt i
      omega
    · exact strictAnti_nat_injOn hks_pos hks_anti (A j) j _ fun i hi ↦
        Nat.sub_add_cancel (Finset.mem_filter.mp hi).2
  have hT₁_le_U : ∀ j ∈ Finset.range k, T₁ j ≤ U j := fun j hj ↦
    (hT₁_lt j hj).le.trans (Nat.le_mul_of_pos_left _ hs)
  have hR_lt : ∀ j ∈ Finset.range k, R j < q ^ j := by
    intro j _
    refine sum_image_pow_lt_of_injOn hq (B j) (fun i ↦ ks i - 1) (fun i hi ↦ ?_) ?_
    · have hnot : ¬ (j ≤ ks i - 1) := (Finset.mem_filter.mp hi).2
      omega
    · exact strictAnti_nat_injOn hks_pos hks_anti (B j) 0 _ fun _ _ ↦ rfl
  have hdR_eq : ∀ j ∈ Finset.range k, d + R j = M j * q ^ j := by
    intro j hj
    have hT₁U := hT₁_le_U j hj
    rw [Finset.mem_range] at hj
    have hU_mul : U j * q ^ j = s * q ^ (k - 1) := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : j ≤ k - 1)]
    have hT₁_mul : T₁ j * q ^ j = ∑ i ∈ A j, q ^ (ks i - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_filter.mp hi).2]
    have hsplit : ∑ i : Fin t, q ^ (ks i - 1) = (∑ i ∈ A j, q ^ (ks i - 1)) + R j :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin t ↦ j ≤ ks i - 1) (fun i : Fin t ↦ q ^ (ks i - 1))).symm
    have hle_sum : ∑ i ∈ A j, q ^ (ks i - 1) ≤ s * q ^ (k - 1) := by
      rw [← hT₁_mul, ← hU_mul]
      exact Nat.mul_le_mul_right _ hT₁U
    have hle_tot : (∑ i ∈ A j, q ^ (ks i - 1)) + R j ≤ s * q ^ (k - 1) := by
      rw [← hsplit]
      exact hd_sub_lt.le.trans (Nat.le_mul_of_pos_left _ hs)
    rw [Nat.sub_mul, hU_mul, hT₁_mul]
    dsimp only [d]
    rw [hsplit]
    omega
  have hterm : ∀ j ∈ Finset.range k, (d + q ^ j - 1) / q ^ j = M j := by
    intro j hj
    have hqj : 0 < q ^ j := pow_pos hq_pos j
    have hR := hR_lt j hj
    have hdR := hdR_eq j hj
    have h1 : q ^ (k - 1) ≤ s * q ^ (k - 1) := Nat.le_mul_of_pos_left _ hs
    apply le_antisymm
    · refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hqj).mpr ?_)
      rw [Nat.succ_mul, ← hdR]
      omega
    · refine (Nat.le_div_iff_mul_le hqj).mpr ?_
      rw [← hdR]
      omega
  rw [TauCeti.griesmerBound_def, Finset.sum_congr rfl hterm]
  have hsum_M : (∑ j ∈ Finset.range k, M j) + (∑ j ∈ Finset.range k, T₁ j) =
      ∑ j ∈ Finset.range k, U j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ Nat.sub_add_cancel (hT₁_le_U j hj)
  have hsum_U : ∑ j ∈ Finset.range k, U j = s * N k := by
    rw [← Finset.mul_sum, Finset.sum_range_reflect (fun m ↦ q ^ m) k]
  have hsum_T₁ : ∑ j ∈ Finset.range k, T₁ j = ∑ i : Fin t, N (ks i) := by
    dsimp only [T₁, A]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub_range : Finset.range (ks i) ⊆ Finset.range k :=
      Finset.range_mono (hks_lt i).le
    have hsub_eq : ∑ j ∈ Finset.range k, (if j ≤ ks i - 1 then q ^ (ks i - 1 - j) else 0) =
        ∑ j ∈ Finset.range (ks i), q ^ (ks i - 1 - j) := by
      rw [← Finset.sum_subset hsub_range (fun j _ hj_not ↦ ?_)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : j < ks i := Finset.mem_range.mp hj
        have h1 : 1 ≤ ks i := hks_pos i
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega) hnot
      · rw [Finset.mem_range] at hj_not
        have h1 : 1 ≤ ks i := hks_pos i
        exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)
    rw [hsub_eq, Finset.sum_range_reflect (fun m ↦ q ^ m) (ks i)]
  have hsum_eq : (∑ j ∈ Finset.range k, M j) + (∑ i : Fin t, N (ks i)) = s * N k := by
    rw [← hsum_T₁, ← hsum_U, hsum_M]
  exact Nat.eq_sub_of_add_eq hsum_eq

/-- Strict step monotonicity of `TauCeti.griesmerBound q k` at `d` whenever `1 ≤ k`:
`TauCeti.griesmerBound q k d < TauCeti.griesmerBound q k (d + 1)`. -/
theorem griesmerBound_solomonStiffler_lt_succ (q : ℕ) {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    TauCeti.griesmerBound q k d < TauCeti.griesmerBound q k (d + 1) := by
  rw [TauCeti.griesmerBound_def, TauCeti.griesmerBound_def]
  refine Finset.sum_lt_sum (fun j _ ↦ Nat.div_le_div_right (by omega))
    ⟨0, Finset.mem_range.mpr hk, ?_⟩
  simp [pow_zero]

private lemma mem_degreeLT_mul_of_mem_degreeLT {F : Type*} [Field F] {k m : ℕ} (hm_le : m ≤ k)
    {P : F[X]} (hP_deg : P.natDegree = k - m) {g : F[X]} (hg : g ∈ Polynomial.degreeLT F m) :
    g * P ∈ Polynomial.degreeLT F k := by
  rw [Polynomial.mem_degreeLT] at hg ⊢
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  rw [← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hg0 hP0)]
  have hg_nat : g.natDegree < m := (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr hg
  rw [Polynomial.natDegree_mul hg0 hP0, hP_deg]
  omega

private lemma exists_mul_eq_of_dvd_of_mem_degreeLT {F : Type*} [Field F] {k m : ℕ}
    (hm_le : m ≤ k) {P : F[X]} (hP_monic : P.Monic) (hP_deg : P.natDegree = k - m)
    {f : F[X]} (hf : f ∈ Polynomial.degreeLT F k) (hdvd : P ∣ f) :
    ∃ g ∈ Polynomial.degreeLT F m, g * P = f := by
  obtain ⟨g, rfl⟩ := hdvd
  refine ⟨g, Polynomial.mem_degreeLT.mpr ?_, mul_comm g P⟩
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  rw [Polynomial.mem_degreeLT, ← Polynomial.natDegree_lt_iff_degree_lt
    (mul_ne_zero hP_monic.ne_zero hg0), Polynomial.natDegree_mul hP_monic.ne_zero hg0, hP_deg] at hf
  rw [← Polynomial.natDegree_lt_iff_degree_lt hg0]
  omega

private lemma pairwise_coprime_of_monic_irreducible_strictMono_natDegree
    {F : Type*} [Field F] {t : ℕ} {P : Fin t → F[X]}
    (hP_monic : ∀ i, (P i).Monic) (hP_irr : ∀ i, Irreducible (P i))
    (hP_deg : StrictMono fun i ↦ (P i).natDegree) :
    Pairwise fun i j ↦ IsCoprime (P i) (P j) := by
  intro i j hij
  refine (EuclideanDomain.dvd_or_coprime (P i) (P j) (hP_irr i)).resolve_left fun hdvd ↦ ?_
  have hdeg_eq : (P i).natDegree = (P j).natDegree := by
    rcases (hP_irr j).dvd_iff.mp hdvd with hu | hassoc
    · exact absurd hu (hP_irr i).not_isUnit
    · exact le_antisymm (Polynomial.natDegree_le_of_dvd hassoc.symm.dvd (hP_monic j).ne_zero)
        (Polynomial.natDegree_le_of_dvd hassoc.dvd (hP_monic i).ne_zero)
  exact hij (hP_deg.injective hdeg_eq)

/-- **Solomon–Stiffler Griesmer linear code construction**: over any finite
field `F` of size `q = Fintype.card F`, given `1 ≤ k`, `1 ≤ s`, and strictly decreasing integers
`k > ks 0 > ks 1 > ... > ks (t - 1) ≥ 1` satisfying `∑_{i < min (s + 1) t} ks i ≤ s * k`, there
exists a `k`-dimensional linear code `C : TauCeti.LinearCode F (Fin n)` of length
`n = s * N k - ∑ i, N (ks i)` (where `N m = ∑ j < m, q ^ j`) and minimum Hamming distance
`d = s * q ^ (k - 1) - ∑ i, q ^ (ks i - 1)` attaining `griesmerBound q k d = n`. -/
theorem exists_solomonStiffler_linearCode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k t s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (ks : Fin t → ℕ)
    (hks_pos : ∀ i : Fin t, 1 ≤ ks i) (hks_anti : StrictAnti ks)
    (hks_lt : ∀ i : Fin t, ks i < k)
    (hks_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin t ↦ i.1 < s + 1), ks i) ≤ s * k) :
    let q := Fintype.card F
    let N : ℕ → ℕ := fun m ↦ ∑ i ∈ Finset.range m, q ^ i
    let n := s * N k - ∑ i : Fin t, N (ks i)
    let d := s * q ^ (k - 1) - ∑ i : Fin t, q ^ (ks i - 1)
    ∃ C : TauCeti.LinearCode F (Fin n),
      Module.finrank F C = k ∧
      (C : Set (Fin n → F)).hammingMinDist = d ∧
      TauCeti.griesmerBound q k d = n := by
  classical
  intro q N n d
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let c : Fin t → ℕ := fun i ↦ k - ks i
  have hc_pos : ∀ i : Fin t, 1 ≤ c i := fun i ↦ by
    have := hks_lt i; dsimp only [c]; omega
  have hc_mono : StrictMono c := fun i j hij ↦ by
    have hlt := hks_anti hij; have h1 := hks_lt i; have h2 := hks_lt j; dsimp only [c]; omega
  have hP_exists : ∀ i : Fin t, ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree = c i :=
    fun i ↦ exists_monic_irreducible_natDegree F (hc_pos i)
  let P : Fin t → F[X] := fun i ↦ Classical.choose (hP_exists i)
  have hP_monic : ∀ i : Fin t, (P i).Monic := fun i ↦ (Classical.choose_spec (hP_exists i)).1
  have hP_irr : ∀ i : Fin t, Irreducible (P i) :=
    fun i ↦ (Classical.choose_spec (hP_exists i)).2.1
  have hP_deg : ∀ i : Fin t, (P i).natDegree = c i :=
    fun i ↦ (Classical.choose_spec (hP_exists i)).2.2
  let V := Polynomial.degreeLT F k
  let eV : V ≃ₗ[F] (Fin k → F) := Polynomial.degreeLTEquiv F k
  let mulPi : ∀ i : Fin t, Polynomial.degreeLT F (ks i) →ₗ[F] V := fun i ↦
    { toFun := fun g ↦ ⟨g.1 * P i,
        mem_degreeLT_mul_of_mem_degreeLT (hks_lt i).le (hP_deg i) g.2⟩
      map_add' := fun g₁ g₂ ↦ Subtype.ext (add_mul g₁.1 g₂.1 (P i))
      map_smul' := fun a g ↦ Subtype.ext (smul_mul_assoc a g.1 (P i)) }
  have hmul_inj : ∀ i : Fin t, Function.Injective (mulPi i) := fun i g₁ g₂ h ↦ by
    have hval : g₁.1 * P i = g₂.1 * P i := congrArg Subtype.val h
    exact Subtype.ext (mul_right_cancel₀ (hP_monic i).ne_zero hval)
  let S : Fin t → Submodule F V := fun i ↦ LinearMap.range (mulPi i)
  have hS_dim : ∀ i : Fin t, Module.finrank F (S i) = ks i := fun i ↦ by
    rw [LinearMap.finrank_range_of_inj (hmul_inj i),
      (Polynomial.degreeLTEquiv F (ks i)).finrank_eq, Module.finrank_fin_fun]
  have hS_mem : ∀ (i : Fin t) (f : V), f ∈ S i ↔ P i ∣ f.1 := by
    intro i f
    constructor
    · rintro ⟨g, rfl⟩; exact dvd_mul_left (P i) g.1
    · intro hdvd
      obtain ⟨g, hg, hgp⟩ :=
        exists_mul_eq_of_dvd_of_mem_degreeLT (hks_lt i).le (hP_monic i) (hP_deg i) f.2 hdvd
      exact ⟨⟨g, hg⟩, Subtype.ext hgp⟩
  let S' : Fin t → Submodule F (Fin k → F) := fun i ↦ (S i).map eV.toLinearMap
  have hS'_dim : ∀ i : Fin t, Module.finrank F (S' i) = ks i := fun i ↦ by
    rw [LinearEquiv.finrank_map_eq, hS_dim i]
  have hS'_pos : ∀ i : Fin t, 1 ≤ Module.finrank F (S' i) := fun i ↦ by
    rw [hS'_dim i]; exact hks_pos i
  let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
  have hP_coprime : Pairwise fun i j ↦ IsCoprime (P i) (P j) :=
    pairwise_coprime_of_monic_irreducible_strictMono_natDegree hP_monic hP_irr fun i j hij ↦ by
      dsimp only; rw [hP_deg i, hP_deg j]; exact hc_mono hij
  have hcover : ∀ Q : Projectivization F (Fin k → F),
      (Finset.univ.filter fun i : Fin t ↦ Q.submodule ≤ S' i).card ≤ s := by
    intro Q
    let I := Finset.univ.filter fun i : Fin t ↦ Q.submodule ≤ S' i
    change I.card ≤ s
    by_contra hlt
    have hs1 : s + 1 ≤ I.card := by omega
    obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hs1
    have hst : s + 1 ≤ t :=
      hs1.trans (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin t)) _)
    let J₀ : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ i.1 < s + 1
    let f₀ : Fin (s + 1) → Fin t := fun r ↦ ⟨r.1, lt_of_lt_of_le r.2 hst⟩
    have hf₀_inj : Function.Injective f₀ := fun r₁ r₂ h ↦
      Fin.ext (by simpa [f₀] using congrArg Fin.val h)
    have hJ₀_eq : Finset.univ.image f₀ = J₀ := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, J₀, Finset.mem_filter]
      exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩
    have hsum_J_le : ∑ i ∈ J, ks i ≤ ∑ i ∈ J₀, ks i := by
      let eJ : Fin (s + 1) ≃o J := J.orderIsoOfFin hJcard
      have heJ_mono : StrictMono (fun r : Fin (s + 1) ↦ (eJ r).1.1) :=
        fun r₁ r₂ hr ↦ Fin.mk_lt_mk.mp (eJ.strictMono hr)
      have hle_r : ∀ r : Fin (s + 1), f₀ r ≤ (eJ r).1 :=
        fun r ↦ Fin.mk_le_mk.mpr (strictMono_val_le _ heJ_mono r)
      have hsum_J : ∑ i ∈ J, ks i = ∑ r : Fin (s + 1), ks (eJ r).1 := by
        rw [← Finset.sum_coe_sort J]
        exact Fintype.sum_equiv eJ.symm _ _ fun _ ↦ by simp
      have hsum_J₀ : ∑ i ∈ J₀, ks i = ∑ r : Fin (s + 1), ks (f₀ r) := by
        rw [← hJ₀_eq, Finset.sum_image (fun r₁ _ r₂ _ h ↦ hf₀_inj h)]
      rw [hsum_J, hsum_J₀]
      exact Finset.sum_le_sum fun r _ ↦ hks_anti.antitone (hle_r r)
    have hsum_c_ge : k ≤ ∑ i ∈ I, c i := by
      have hsum_add : (∑ i ∈ J, c i) + (∑ i ∈ J, ks i) = s * k + k := by
        rw [← Finset.sum_add_distrib]
        have hterm : ∑ i ∈ J, (c i + ks i) = ∑ _i ∈ J, k :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hks_lt i).le
        rw [hterm, Finset.sum_const, smul_eq_mul, hJcard, Nat.add_mul, one_mul]
      have hle_I : ∑ i ∈ J, c i ≤ ∑ i ∈ I, c i := Finset.sum_le_sum_of_subset hJI
      have hle_sk : ∑ i ∈ J, ks i ≤ s * k := hsum_J_le.trans hks_sum
      dsimp only [c] at hsum_add hle_I ⊢
      omega
    let v : V := eV.symm Q.rep
    have hv_ne : v.1 ≠ 0 := by
      intro h0
      have hv0 : v = 0 := Subtype.ext h0
      apply Q.rep_ne_zero
      rw [← eV.apply_symm_apply Q.rep]
      change eV v = 0
      rw [hv0, map_zero]
    have hdvd_all : ∀ i ∈ I, P i ∣ v.1 := by
      intro i hi
      have hsub : Q.submodule ≤ S' i := (Finset.mem_filter.mp hi).2
      have hrep : Q.rep ∈ S' i := (TauCeti.rep_mem_iff_submodule_le Q (S' i)).mpr hsub
      have hv_mem : v ∈ S i := by
        rcases Submodule.mem_map.mp hrep with ⟨w, hw, hwq⟩
        have hweq : w = v := eV.injective (by simpa [v] using hwq)
        exact hweq ▸ hw
      exact (hS_mem i v).mp hv_mem
    have hprod_dvd : (∏ i ∈ I, P i) ∣ v.1 :=
      Finset.prod_dvd_of_coprime (hP_coprime.set_pairwise I) hdvd_all
    have hprod_deg : (∏ i ∈ I, P i).natDegree = ∑ i ∈ I, c i := by
      rw [Polynomial.natDegree_prod_of_monic I P fun i _ ↦ hP_monic i]
      exact Finset.sum_congr rfl fun i _ ↦ hP_deg i
    have hv_deg : v.1.natDegree < k :=
      (Polynomial.natDegree_lt_iff_degree_lt hv_ne).mpr (Polynomial.mem_degreeLT.mp v.2)
    have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hv_ne
    dsimp only [c] at hsum_c_ge hprod_deg
    omega
  let M := TauCeti.solomonStifflerMultiset s S'
  have hM_card : M.card = n := by
    have hc := TauCeti.card_solomonStifflerMultiset hcover
    simp_rw [hS'_dim] at hc
    change M.card + ∑ i : Fin t, N (ks i) = s * N k at hc
    omega
  have hpos : ∑ i : Fin t, q ^ (Module.finrank F (S' i) - 1) < s * q ^ (k - 1) := by
    simp_rw [hS'_dim]
    have hlt : ∑ i : Fin t, q ^ (ks i - 1) < q ^ (k - 1) := by
      refine sum_image_pow_lt_of_injOn hq2 Finset.univ (fun i ↦ ks i - 1) (fun i _ ↦ ?_) ?_
      · have := hks_pos i; have := hks_lt i; omega
      · exact strictAnti_nat_injOn hks_pos hks_anti Finset.univ 0 _ fun _ _ ↦ rfl
    exact hlt.trans_le (Nat.le_mul_of_pos_left _ hs)
  have hM_span : M.IsSpanning :=
    TauCeti.isSpanning_solomonStifflerMultiset hk hcover hS'_pos hpos
  let C := TauCeti.reindex M.toFinLinearCode (finCongr hM_card.symm)
  have hC_dim : Module.finrank F C = k := by
    rw [TauCeti.finrank_reindex, M.finrank_toFinLinearCode hM_span]
  have hC_ne : C ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hC_dim; omega
  have hd_le : d ≤ (C : Set (Fin n → F)).hammingMinDist := by
    rw [TauCeti.hammingMinDist_reindex]
    have hC₀_ne : M.toFinLinearCode ≠ ⊥ := by
      intro hbot
      have hdim0 := M.finrank_toFinLinearCode hM_span
      rw [hbot, finrank_bot] at hdim0; omega
    have hC₀_add : M.toFinLinearCode.toAddSubgroup ≠ ⊥ :=
      fun h ↦ hC₀_ne (Submodule.toAddSubgroup_injective h)
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hC₀_add]
    refine (M.forall_le_hammingNorm_toFinLinearCode_iff hM_span d).mpr fun H hH ↦ ?_
    have hle := TauCeti.le_card_sub_evalSubspace_solomonStifflerMultiset hk hcover hS'_pos hH
    simp_rw [hS'_dim] at hle
    have heval := M.evalSubspace_le_card H
    dsimp only [M] at hle heval ⊢
    dsimp only [d, q] at hle ⊢
    omega
  have hgriesmer : TauCeti.griesmerBound q k d = n :=
    griesmerBound_solomonStiffler_eq hq2 hk hs ks hks_pos hks_anti hks_lt
  have hmin_eq : (C : Set (Fin n → F)).hammingMinDist = d := by
    apply le_antisymm _ hd_le
    by_contra hnot
    have hd1 : d + 1 ≤ (C : Set (Fin n → F)).hammingMinDist := by omega
    have hg1 := TauCeti.griesmerBound_mono_right hd1 q k
    have hg2 := TauCeti.griesmerBound_le_card hC_ne
    rw [hC_dim, Fintype.card_fin] at hg2
    have hlt := griesmerBound_solomonStiffler_lt_succ q hk d
    dsimp only [n, d, N, q] at *
    omega
  exact ⟨C, hC_dim, hmin_eq, hgriesmer⟩

/-- Concrete non-vacuity witness for `exists_solomonStiffler_linearCode` over `ZMod 2` with
`k = 4`, `s = 1`, `t = 1`, `ks = fun _ ↦ 2`: produces a `[12, 4, 6]_2` Griesmer linear code. -/
theorem witness_solomonStiffler_linearCode_zmod_two :
    ∃ C : TauCeti.LinearCode (ZMod 2) (Fin 12),
      Module.finrank (ZMod 2) C = 4 ∧
      (C : Set (Fin 12 → ZMod 2)).hammingMinDist = 6 ∧
      TauCeti.griesmerBound (Fintype.card (ZMod 2)) 4 6 = 12 := by
  obtain ⟨C, hdim, hdist, hg⟩ := exists_solomonStiffler_linearCode (F := ZMod 2) (k := 4)
    (t := 1) (s := 1) (by omega) (by omega) (fun _ ↦ 2) (fun _ ↦ by omega)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne) (fun _ ↦ by omega) (by decide)
  let C' : TauCeti.LinearCode (ZMod 2) (Fin 12) := TauCeti.reindex C (finCongr (by decide))
  have hd6 : 1 * Fintype.card (ZMod 2) ^ (4 - 1) -
      ∑ _i : Fin 1, Fintype.card (ZMod 2) ^ (2 - 1) = 6 := by decide
  refine ⟨C', ?_, ?_, ?_⟩
  · rw [TauCeti.finrank_reindex, hdim]
  · rw [TauCeti.hammingMinDist_reindex, hdist, hd6]
  · rw [← hd6, hg]; decide

end SolomonStifflerConstruction

end Papers.arxiv_2511_15207
