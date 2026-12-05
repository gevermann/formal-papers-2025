module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Yin Lee, Samy Tindel, "On the Fourier
   dimension of fractional Brownian graphs", arXiv:2510.09818, https://arxiv.org/abs/2510.09818v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09818.Defs
public import Papers.arxiv_2510_09818.VarianceDerivatives
public import Papers.arxiv_2510_09818.SimplexDerivs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Partition Derivatives and Faà di Bruno Formula (`lem:fdb`)

This module proves the block-derivative API (`blockDeriv`) and the Faà di Bruno expansion over
`2`-partitions `twoPartitions L.toFinset` when third mixed partial derivatives vanish
(`arXiv:2510.09818v1`, `fourier-dim-4.tex`, Lemma `lem:fdb`):

- `blockDeriv`: first-order or second-order coordinate derivative along a block `B : Finset (Fin I)`
  of size `1` or `2`.
- `iteratedPartialDeriv_exp_mul_eq_sum_twoPartitions_of_isOpen` and
  `iteratedPartialDeriv_exp_mul_eq_sum_twoPartitions`: general exponential Faà di Bruno formulas.
- `iteratedPartialDeriv_fbmGaussianExp_eq_sum_twoPartitions` (`lem:fdb`): specialized formula for
  `Real.exp (2 * π^2 * fbmVarKernel H a ·)` on `positiveSimplex I`.
-/

public section

open Finset

namespace Papers.arxiv_2510_09818

section FaaDiBruno

/-- Block derivative `g^{(B)}` for `B : Finset (Fin I)` of size `1` or `2`:
`partialDeriv i g s` for `B = {i}`, and `partialDeriv i (partialDeriv j g) s` for
`B = {i, j}` with `i < j`. -/
noncomputable def blockDeriv {I : ℕ} (g : (Fin I → ℝ) → ℝ) (B : Finset (Fin I))
    (s : Fin I → ℝ) : ℝ :=
  if h1 : B.card = 1 then partialDeriv (B.min' (Finset.card_pos.mp (by omega))) g s
  else if h2 : B.card = 2 then
    partialDeriv (B.min' (Finset.card_pos.mp (by omega)))
      (partialDeriv (B.max' (Finset.card_pos.mp (by omega))) g) s
  else 0

theorem blockDeriv_def {I : ℕ} (g : (Fin I → ℝ) → ℝ) (B : Finset (Fin I)) (s : Fin I → ℝ) :
    blockDeriv g B s =
      if h1 : B.card = 1 then partialDeriv (B.min' (Finset.card_pos.mp (by omega))) g s
      else if h2 : B.card = 2 then
        partialDeriv (B.min' (Finset.card_pos.mp (by omega)))
          (partialDeriv (B.max' (Finset.card_pos.mp (by omega))) g) s
      else 0 := by rfl

@[simp]
theorem blockDeriv_singleton {I : ℕ} (g : (Fin I → ℝ) → ℝ) (i : Fin I) (s : Fin I → ℝ) :
    blockDeriv g {i} s = partialDeriv i g s := by simp [blockDeriv_def]

theorem blockDeriv_pair_lt {I : ℕ} (g : (Fin I → ℝ) → ℝ) {i j : Fin I} (hij : i < j)
    (s : Fin I → ℝ) : blockDeriv g {i, j} s = partialDeriv i (partialDeriv j g) s := by
  have hmin : ({i, j} : Finset (Fin I)).min' ⟨i, by simp⟩ = i :=
    (Finset.min'_eq_iff _ _ i).mpr ⟨by simp, fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy <;> [exact le_rfl; simp_all [hij.le]]⟩
  have hmax : ({i, j} : Finset (Fin I)).max' ⟨i, by simp⟩ = j :=
    (Finset.max'_eq_iff _ _ j).mpr ⟨by simp, fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy <;> [exact hij.le; simp_all]⟩
  simp [blockDeriv_def, Finset.card_pair hij.ne, hmin, hmax]

theorem blockDeriv_pair {I : ℕ} {U : Set (Fin I → ℝ)} (hU : IsOpen U)
    {g : (Fin I → ℝ) → ℝ} (hg : ContDiffOn ℝ ⊤ g U) {i j : Fin I} (hij : i ≠ j)
    {s : Fin I → ℝ} (hs : s ∈ U) :
    blockDeriv g {i, j} s = partialDeriv i (partialDeriv j g) s := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact blockDeriv_pair_lt g h s
  · exact absurd rfl hij
  · rw [Finset.pair_comm, blockDeriv_pair_lt g h s, partialDeriv_comm_of_isOpen hU hg hs]

theorem contDiffOn_blockDeriv_of_isOpen {I : ℕ} {U : Set (Fin I → ℝ)} (hU : IsOpen U)
    {g : (Fin I → ℝ) → ℝ} (hg : ContDiffOn ℝ ⊤ g U) (B : Finset (Fin I)) :
    ContDiffOn ℝ ⊤ (blockDeriv g B) U := by
  by_cases h1 : B.card = 1
  · exact (contDiffOn_partialDeriv_of_isOpen hU hg _).congr fun s _ ↦ by
      simp [blockDeriv_def, h1]; rfl
  · by_cases h2 : B.card = 2
    · exact (contDiffOn_partialDeriv_of_isOpen hU
        (contDiffOn_partialDeriv_of_isOpen hU hg _) _).congr fun s _ ↦ by
          simp [blockDeriv_def, h2]; rfl
    · exact (contDiffOn_const (c := (0 : ℝ))).congr fun s _ ↦ by simp [blockDeriv_def, h1, h2]

private lemma partialDeriv_finset_prod {I : ℕ} {α : Type*} [DecidableEq α]
    {U : Set (Fin I → ℝ)} (hU : IsOpen U) (P : Finset α) (f : α → (Fin I → ℝ) → ℝ)
    (hf : ∀ b ∈ P, ContDiffOn ℝ ⊤ (f b) U) {s : Fin I → ℝ} (hs : s ∈ U) (i : Fin I) :
    partialDeriv i (fun y ↦ ∏ b ∈ P, f b y) s =
      ∑ b ∈ P, partialDeriv i (f b) s * ∏ b' ∈ P.erase b, f b' s := by
  have hderiv : HasDerivAt (fun t ↦ ∏ b ∈ P, f b (Function.update s i t))
      (∑ b ∈ P, partialDeriv i (f b) s * ∏ b' ∈ P.erase b, f b' s) (s i) := by
    induction P using Finset.induction_on with
    | empty => simp [hasDerivAt_const]
    | @insert a P ha ih =>
      have hmul := (hasDerivAt_update_partialDeriv hU (hf a (by simp)) hs i).mul
        (ih (fun b hb ↦ hf b (by simp [hb])))
      simp only [Function.update_eq_self, Finset.prod_insert ha, Finset.sum_insert ha,
        Finset.erase_insert ha] at hmul ⊢
      refine hmul.congr_deriv ?_; rw [Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Finset.erase_insert_of_ne (a := a) (b := b) (fun h ↦ ha (h.symm ▸ hb)),
        Finset.prod_insert (by simp [ha])]; ring
  rw [partialDeriv_apply, hderiv.deriv]

private lemma notMem_of_mem_twoPartitions {I : ℕ} {i : Fin I} {S : Finset (Fin I)} (hi : i ∉ S)
    {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S) {B : Finset (Fin I)} (hB : B ∈ P) :
    i ∉ B :=
  fun hx ↦ hi (((mem_twoPartitions_iff.mp hP).2.2 ▸ Finset.subset_biUnion_of_mem id hB) hx)

private lemma mem_twoPartitions_insert {I : ℕ} {A S : Finset (Fin I)}
    {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (hcA : A.card = 1 ∨ A.card = 2) (hdisj : Disjoint A S) :
    insert A P ∈ twoPartitions (A ∪ S) := by
  obtain ⟨hc, hd, hu⟩ := mem_twoPartitions_iff.mp hP
  have hsub : ∀ B ∈ P, B ⊆ S := fun B hB ↦ hu ▸ Finset.subset_biUnion_of_mem id hB
  refine mem_twoPartitions_iff.mpr ⟨fun B hB ↦ ?_, fun X hX Y hY hne ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.mp hB with rfl | hB <;> [exact hcA; exact hc B hB]
  · rcases Finset.mem_insert.mp hX with rfl | hX <;>
      rcases Finset.mem_insert.mp hY with hY | hY
    exacts [absurd hY.symm hne, hdisj.mono_right (hsub Y hY),
      (hY ▸ hdisj.mono_right (hsub X hX)).symm, hd X hX Y hY hne]
  · rw [Finset.biUnion_insert, id_eq, hu]

private lemma mem_twoPartitions_erase {I : ℕ} {A S : Finset (Fin I)}
    {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S) (hA : A ∈ P) :
    P.erase A ∈ twoPartitions (S \ A) := by
  obtain ⟨hc, hd, hu⟩ := mem_twoPartitions_iff.mp hP
  refine mem_twoPartitions_iff.mpr ⟨fun B hB ↦ hc B (Finset.erase_subset _ _ hB),
    fun X hX Y hY hne ↦ hd X (Finset.erase_subset _ _ hX) Y (Finset.erase_subset _ _ hY) hne, ?_⟩
  ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_erase, Finset.mem_sdiff]
  refine ⟨fun ⟨B, ⟨hBA, hBP⟩, hxB⟩ ↦ ⟨hu ▸ Finset.mem_biUnion.mpr ⟨B, hBP, hxB⟩, fun hxA ↦
      Finset.disjoint_left.mp (hd B hBP A hA hBA) hxB hxA⟩, fun ⟨hxS, hxA⟩ ↦ ?_⟩
  obtain ⟨B, hBP, hxB⟩ := Finset.mem_biUnion.mp (hu.symm ▸ hxS)
  exact ⟨B, ⟨fun heq ↦ hxA (heq ▸ hxB), hBP⟩, hxB⟩

private lemma sum_twoPartitions_insert {I : ℕ} {i : Fin I} {S : Finset (Fin I)} (hi : i ∉ S)
    (F : Finset (Finset (Fin I)) → ℝ) :
    ∑ P' ∈ twoPartitions (insert i S), F P' =
      (∑ P ∈ twoPartitions S, F (insert {i} P)) +
      ∑ P ∈ twoPartitions S, ∑ B₀ ∈ P.filter (·.card = 1),
        F (insert (insert i B₀) (P.erase B₀)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (twoPartitions (insert i S))
    (fun P' ↦ ({i} : Finset (Fin I)) ∈ P') F]
  have h1 : ∑ P' ∈ (twoPartitions (insert i S)).filter (fun P' ↦ ({i} : Finset (Fin I)) ∈ P'),
      F P' = ∑ P ∈ twoPartitions S, F (insert {i} P) := by
    symm; refine Finset.sum_bij (fun P _ ↦ insert {i} P) (fun P hP ↦ Finset.mem_filter.mpr
      ⟨by simpa [Finset.singleton_union] using
          mem_twoPartitions_insert hP (Or.inl rfl) (Finset.disjoint_singleton_left.mpr hi),
        Finset.mem_insert_self _ _⟩)
      (fun P₁ h₁ P₂ h₂ heq ↦ by
        have h' := congrArg (fun Q ↦ Q.erase ({i} : Finset (Fin I))) heq
        rwa [Finset.erase_insert (fun h ↦ notMem_of_mem_twoPartitions hi h₁ h (by simp)),
          Finset.erase_insert (fun h ↦ notMem_of_mem_twoPartitions hi h₂ h (by simp))] at h')
      (fun P' hP' ↦ ⟨P'.erase {i}, by
        rw [Finset.mem_filter] at hP'
        simpa [Finset.sdiff_singleton_eq_erase, Finset.erase_insert_of_ne, hi] using
          mem_twoPartitions_erase hP'.1 hP'.2, Finset.insert_erase (Finset.mem_filter.mp hP').2⟩)
      (fun _ _ ↦ rfl)
  have h2 : ∑ P' ∈ (twoPartitions (insert i S)).filter (fun P' ↦ ({i} : Finset (Fin I)) ∉ P'),
      F P' = ∑ P ∈ twoPartitions S, ∑ B₀ ∈ P.filter (·.card = 1),
        F (insert (insert i B₀) (P.erase B₀)) := by
    rw [Finset.sum_sigma' (twoPartitions S) (fun P ↦ P.filter (·.card = 1))
      (fun P B₀ ↦ F (insert (insert i B₀) (P.erase B₀)))]
    symm; refine Finset.sum_bij (fun x _ ↦ insert (insert i x.2) (x.1.erase x.2))
      (fun ⟨P, B₀⟩ hx ↦ ?_) (fun ⟨P₁, B₁⟩ h₁ ⟨P₂, B₂⟩ h₂ heq ↦ ?_) (fun P' hP' ↦ ?_)
      (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma, Finset.mem_filter] at hx; obtain ⟨hP, hBP, hB0c⟩ := hx
      have hc2 : (insert i B₀).card = 2 := by
        rw [Finset.card_insert_of_notMem (notMem_of_mem_twoPartitions hi hP hBP), hB0c]
      have hsub : B₀ ⊆ S := (mem_twoPartitions_iff.mp hP).2.2 ▸ Finset.subset_biUnion_of_mem id hBP
      have huni : insert i B₀ ∪ (S \ B₀) = insert i S := by
        rw [Finset.insert_union, Finset.union_sdiff_of_subset hsub]
      refine Finset.mem_filter.mpr ⟨huni ▸ mem_twoPartitions_insert
        (mem_twoPartitions_erase hP hBP) (Or.inr hc2) (Finset.disjoint_insert_left.mpr
          ⟨fun h ↦ hi (Finset.sdiff_subset h), disjoint_sdiff_self_right⟩), fun hm ↦ ?_⟩
      rcases Finset.mem_insert.mp hm with h | h
      · have h1 := congrArg Finset.card h; simp [hc2] at h1
      · exact notMem_of_mem_twoPartitions hi hP (Finset.erase_subset _ _ h) (by simp)
    · rw [Finset.mem_sigma, Finset.mem_filter] at h₁ h₂
      have heq_ins : insert i B₁ = insert i B₂ :=
        (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self _ _)).resolve_right fun hm ↦
          notMem_of_mem_twoPartitions hi h₂.1 (Finset.erase_subset _ _ hm) (by simp)
      have hB_eq : B₁ = B₂ := by
        have h' := congrArg (fun s ↦ s.erase i) heq_ins
        rwa [Finset.erase_insert (notMem_of_mem_twoPartitions hi h₁.1 h₁.2.1),
          Finset.erase_insert (notMem_of_mem_twoPartitions hi h₂.1 h₂.2.1)] at h'
      subst hB_eq
      have heq_er := congrArg (fun Q ↦ Q.erase (insert i B₁)) heq
      rw [Finset.erase_insert fun hm ↦ notMem_of_mem_twoPartitions hi h₁.1
          (Finset.erase_subset _ _ hm) (by simp),
        Finset.erase_insert fun hm ↦ notMem_of_mem_twoPartitions hi h₂.1
          (Finset.erase_subset _ _ hm) (by simp)] at heq_er
      have hP_eq : P₁ = P₂ := by
        have h' := congrArg (insert B₁) heq_er
        rwa [Finset.insert_erase h₁.2.1, Finset.insert_erase h₂.2.1] at h'
      subst hP_eq; rfl
    · obtain ⟨hP'm, hnot⟩ := Finset.mem_filter.mp hP'
      obtain ⟨hc, hd, hu⟩ := mem_twoPartitions_iff.mp hP'm
      obtain ⟨Bᵢ, hBᵢP, hiBᵢ⟩ := Finset.mem_biUnion.mp (hu.symm ▸ Finset.mem_insert_self i S)
      dsimp only [id_eq] at hiBᵢ
      have hBᵢc : Bᵢ.card = 2 := (hc Bᵢ hBᵢP).resolve_left fun h1 ↦ by
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        exact hnot ((Finset.mem_singleton.mp hiBᵢ).symm ▸ hBᵢP)
      let B₀ := Bᵢ.erase i
      have hB0c : B₀.card = 1 := by simp [B₀, Finset.card_erase_of_mem hiBᵢ, hBᵢc]
      have hB0_not : B₀ ∉ P'.erase Bᵢ := fun hm ↦ by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < B₀.card)
        exact Finset.disjoint_left.mp (hd B₀ (Finset.erase_subset _ _ hm) Bᵢ hBᵢP
          (Finset.mem_erase.mp hm).1) hx (Finset.erase_subset _ _ hx)
      have hsub : Bᵢ ⊆ insert i S := hu ▸ Finset.subset_biUnion_of_mem id hBᵢP
      have huni : B₀ ∪ (insert i S \ Bᵢ) = S := by
        ext x; simp only [B₀, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff,
          Finset.mem_insert]
        refine ⟨?_, fun hx ↦ if hxB : x ∈ Bᵢ then Or.inl ⟨fun h ↦ hi (h ▸ hx), hxB⟩
          else Or.inr ⟨Or.inr hx, hxB⟩⟩
        rintro (⟨hne, hxB⟩ | ⟨hxIS, hxB⟩)
        · exact (Finset.mem_insert.mp (hsub hxB)).resolve_left hne
        · exact hxIS.resolve_left fun hxi ↦ hxB (hxi ▸ hiBᵢ)
      refine ⟨⟨insert B₀ (P'.erase Bᵢ), B₀⟩, Finset.mem_sigma.mpr ⟨huni ▸
        mem_twoPartitions_insert (mem_twoPartitions_erase hP'm hBᵢP) (Or.inl hB0c)
          (Finset.disjoint_left.mpr fun _ hx h2 ↦ (Finset.mem_sdiff.mp h2).2
            (Finset.erase_subset _ _ hx)), Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
          hB0c⟩⟩, by simp only [B₀, Finset.erase_insert hB0_not, Finset.insert_erase hiBᵢ,
            Finset.insert_erase hBᵢP]⟩
  rw [h1, h2]

/-- General Faà di Bruno formula on an arbitrary open set `U ⊆ Fin I → ℝ` for `exp (c * g)` when
third mixed partials along distinct coordinates of `L` vanish on `U`. -/
theorem iteratedPartialDeriv_exp_mul_eq_sum_twoPartitions_of_isOpen {I : ℕ}
    {U : Set (Fin I → ℝ)} (hU : IsOpen U) (c : ℝ) {g : (Fin I → ℝ) → ℝ}
    (hg : ContDiffOn ℝ ⊤ g U) {L : List (Fin I)} (hL : L.Nodup)
    (h3 : ∀ a ∈ L, ∀ b ∈ L, ∀ d ∈ L, a ≠ b → a ≠ d → b ≠ d →
      ∀ s ∈ U, partialDeriv a (partialDeriv b (partialDeriv d g)) s = 0)
    {s : Fin I → ℝ} (hs : s ∈ U) :
    iteratedPartialDeriv L (fun y ↦ Real.exp (c * g y)) s =
      ∑ P ∈ twoPartitions L.toFinset,
        c ^ P.card * Real.exp (c * g s) * ∏ B ∈ P, blockDeriv g B s := by
  induction L generalizing s with
  | nil => simp [iteratedPartialDeriv_nil, twoPartitions_empty]
  | @cons i L ih =>
    obtain ⟨hiL, hL'⟩ := List.nodup_cons.mp hL
    have h3' : ∀ a ∈ L, ∀ b ∈ L, ∀ d ∈ L, a ≠ b → a ≠ d → b ≠ d →
        ∀ y ∈ U, partialDeriv a (partialDeriv b (partialDeriv d g)) y = 0 :=
      fun a ha b hb d hd ↦ h3 a (by simp [ha]) b (by simp [hb]) d (by simp [hd])
    rw [iteratedPartialDeriv_cons, partialDeriv_congr_isOpen hU (fun _ hy ↦ ih hL' h3' hy) hs i]
    have hterm_deriv : ∀ P ∈ twoPartitions L.toFinset, HasDerivAt
          (fun t ↦ c ^ P.card * Real.exp (c * g (Function.update s i t)) *
            ∏ B ∈ P, blockDeriv g B (Function.update s i t))
          (c ^ (P.card + 1) * Real.exp (c * g s) *
            (blockDeriv g {i} s * ∏ B ∈ P, blockDeriv g B s) +
          ∑ B₀ ∈ P.filter (·.card = 1), c ^ P.card * Real.exp (c * g s) *
            (blockDeriv g (insert i B₀) s * ∏ B ∈ P.erase B₀, blockDeriv g B s)) (s i) :=
      fun P hP ↦ by
        have hexp : HasDerivAt (fun t ↦ Real.exp (c * g (Function.update s i t)))
            (c * Real.exp (c * g s) * partialDeriv i g s) (s i) := by
          simpa [Function.update_eq_self, mul_assoc, mul_comm, mul_left_comm] using
            ((hasDerivAt_update_partialDeriv hU hg hs i).const_mul c).exp
        have hmul := (hexp.const_mul (c ^ P.card)).mul (hasDerivAt_update_partialDeriv hU
          (contDiffOn_prod (t := P) fun B _ ↦ contDiffOn_blockDeriv_of_isOpen hU hg B) hs i)
        simp only [Function.update_eq_self] at hmul
        have hprod_eq : partialDeriv i (fun y ↦ ∏ B ∈ P, blockDeriv g B y) s =
            ∑ B₀ ∈ P.filter (·.card = 1),
              blockDeriv g (insert i B₀) s * ∏ B ∈ P.erase B₀, blockDeriv g B s := by
          rw [partialDeriv_finset_prod hU P (blockDeriv g)
              (fun B _ ↦ contDiffOn_blockDeriv_of_isOpen hU hg B) hs i,
            ← Finset.sum_filter_add_sum_filter_not P (·.card = 1)]
          have hs1 : (∑ B₀ ∈ P.filter (·.card = 1),
              partialDeriv i (blockDeriv g B₀) s * ∏ b' ∈ P.erase B₀, blockDeriv g b' s) =
              ∑ B₀ ∈ P.filter (·.card = 1),
                blockDeriv g (insert i B₀) s * ∏ b' ∈ P.erase B₀, blockDeriv g b' s :=
            Finset.sum_congr rfl fun B₀ hB ↦ by
              obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hB).2
              have haL : a ∈ L := List.mem_toFinset.mp (((mem_twoPartitions_iff.mp hP).2.2 ▸
                Finset.subset_biUnion_of_mem id (Finset.mem_filter.mp hB).1) (by simp))
              have hia : i ≠ a := fun h ↦ hiL (h ▸ haL)
              rw [partialDeriv_congr_isOpen hU (fun y _ ↦ blockDeriv_singleton g a y) hs i,
                ← blockDeriv_pair hU hg hia hs]
          have hs2 : (∑ B₀ ∈ P.filter (fun B ↦ ¬ B.card = 1),
              partialDeriv i (blockDeriv g B₀) s * ∏ b' ∈ P.erase B₀, blockDeriv g b' s) = 0 :=
            Finset.sum_eq_zero fun B₀ hB ↦ by
              rw [Finset.mem_filter] at hB
              obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp
                (((mem_twoPartitions_iff.mp hP).1 B₀ hB.1).resolve_left hB.2)
              have hsub : {a, b} ⊆ L.toFinset :=
                (mem_twoPartitions_iff.mp hP).2.2 ▸ Finset.subset_biUnion_of_mem id hB.1
              have haL : a ∈ L := List.mem_toFinset.mp (hsub (by simp))
              have hbL : b ∈ L := List.mem_toFinset.mp (hsub (by simp))
              rw [partialDeriv_congr_isOpen hU (fun y hy ↦ blockDeriv_pair hU hg hab hy) hs i,
                h3 i (by simp) a (by simp [haL]) b (by simp [hbL])
                  (fun h ↦ hiL (h ▸ haL)) (fun h ↦ hiL (h ▸ hbL)) hab s hs, zero_mul]
          rw [hs1, hs2, add_zero]
        refine hmul.congr_deriv ?_
        rw [hprod_eq, Finset.mul_sum]; simp only [blockDeriv_singleton, pow_succ]; congr 1; ring
    have hi_not : i ∉ L.toFinset := by simpa using hiL
    rw [partialDeriv_apply, (HasDerivAt.fun_sum hterm_deriv).deriv, Finset.sum_add_distrib,
      List.toFinset_cons, sum_twoPartitions_insert hi_not]
    congr 1
    · refine Finset.sum_congr rfl fun P hP ↦ ?_
      have hns := fun hm ↦ notMem_of_mem_twoPartitions hi_not hP hm (Finset.mem_singleton_self i)
      rw [Finset.card_insert_of_notMem hns, Finset.prod_insert hns]
    · refine Finset.sum_congr rfl fun P hP ↦ Finset.sum_congr rfl fun B₀ hB₀ ↦ ?_
      have hnp : insert i B₀ ∉ P.erase B₀ := fun hm ↦ notMem_of_mem_twoPartitions hi_not hP
        (Finset.erase_subset _ _ hm) (Finset.mem_insert_self i B₀)
      rw [Finset.card_insert_of_notMem hnp, Finset.card_erase_add_one (Finset.mem_filter.mp hB₀).1,
        Finset.prod_insert hnp]

private lemma partialDeriv3_eq_zero_perm {I : ℕ} {U : Set (Fin I → ℝ)} (hU : IsOpen U)
    {g : (Fin I → ℝ) → ℝ} (hg : ContDiffOn ℝ ⊤ g U)
    (h3 : ∀ {i₁ i₂ i₃ : Fin I}, i₁ < i₂ → i₂ < i₃ →
      ∀ s ∈ U, partialDeriv i₁ (partialDeriv i₂ (partialDeriv i₃ g)) s = 0)
    {a b d : Fin I} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) {s : Fin I → ℝ} (hs : s ∈ U) :
    partialDeriv a (partialDeriv b (partialDeriv d g)) s = 0 := by
  have hs1 : ∀ x y z u, u ∈ U → partialDeriv z (partialDeriv x (partialDeriv y g)) u =
      partialDeriv z (partialDeriv y (partialDeriv x g)) u := fun x y z u hu ↦
    partialDeriv_congr_isOpen hU (fun v hv ↦ partialDeriv_comm_of_isOpen hU hg hv x y) hu z
  have hs2 : ∀ x y z u, u ∈ U → partialDeriv x (partialDeriv y (partialDeriv z g)) u =
      partialDeriv y (partialDeriv x (partialDeriv z g)) u := fun x y z u hu ↦
    partialDeriv_comm_of_isOpen hU (contDiffOn_partialDeriv_of_isOpen hU hg z) hu x y
  rcases lt_or_gt_of_ne hbd with hbd' | hdb <;> [skip; rw [hs1 b d a s hs]]
  · rcases lt_or_gt_of_ne hab with hab' | hba <;> [exact h3 hab' hbd' s hs; rw [hs2 a b d s hs]]
    rcases lt_or_gt_of_ne had with had' | hda <;>
      [exact h3 hba had' s hs; (rw [hs1 a d b s hs]; exact h3 hbd' hda s hs)]
  · rcases lt_or_gt_of_ne had with had' | hda <;> [exact h3 had' hdb s hs; rw [hs2 a d b s hs]]
    rcases lt_or_gt_of_ne hab with hab' | hba <;>
      [exact h3 hda hab' s hs; (rw [hs1 a b d s hs]; exact h3 hdb hba s hs)]

/-- Faà di Bruno formula on `positiveSimplex I` for any `c : ℝ` and smooth `g` whose ordered
third mixed partial derivatives vanish on `positiveSimplex I`. -/
theorem iteratedPartialDeriv_exp_mul_eq_sum_twoPartitions {I : ℕ} (c : ℝ)
    {g : (Fin I → ℝ) → ℝ} (hg : ContDiffOn ℝ ⊤ g (positiveSimplex I))
    (h3 : ∀ {i₁ i₂ i₃ : Fin I}, i₁ < i₂ → i₂ < i₃ →
      ∀ s ∈ positiveSimplex I, partialDeriv i₁ (partialDeriv i₂ (partialDeriv i₃ g)) s = 0)
    {L : List (Fin I)} (hL : L.Nodup) {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) :
    iteratedPartialDeriv L (fun y ↦ Real.exp (c * g y)) s =
      ∑ P ∈ twoPartitions L.toFinset,
        c ^ P.card * Real.exp (c * g s) * ∏ B ∈ P, blockDeriv g B s :=
  iteratedPartialDeriv_exp_mul_eq_sum_twoPartitions_of_isOpen (isOpen_positiveSimplex I) c hg hL
    (fun _ _ _ _ _ _ hab had hbd _ hy ↦
      partialDeriv3_eq_zero_perm (isOpen_positiveSimplex I) hg h3 hab had hbd hy) hs

/-- **Lemma (`lem:fdb`)**: Faà di Bruno expansion specialized to `c = 2 * Real.pi ^ 2` and
`g = fbmVarKernel H a` on `positiveSimplex I`. -/
theorem iteratedPartialDeriv_fbmGaussianExp_eq_sum_twoPartitions {I : ℕ} (H : ℝ)
    (a : Fin I → ℝ) {L : List (Fin I)} (hL : L.Nodup)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) :
    iteratedPartialDeriv L (fun y ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a y)) s =
      ∑ P ∈ twoPartitions L.toFinset,
        (2 * Real.pi ^ 2) ^ P.card * Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s) *
          ∏ B ∈ P, blockDeriv (fbmVarKernel H a) B s :=
  iteratedPartialDeriv_exp_mul_eq_sum_twoPartitions (2 * Real.pi ^ 2)
    (contDiffOn_fbmVarKernel H a)
    (fun h12 h23 _ hs' ↦ partialDeriv3_fbmVarKernel_eq_zero H a hs' h12 h23) hL hs

end FaaDiBruno

end Papers.arxiv_2510_09818
