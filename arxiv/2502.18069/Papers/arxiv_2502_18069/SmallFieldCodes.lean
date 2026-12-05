module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Altaf Alshuhail, Rowena Alma Betty, Lucky
   Galvez, "Duality of Codes over Non-unital Rings of Order Six", arXiv:2502.18069 (v1),
   https://arxiv.org/abs/2502.18069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18069.Duality
public import TauCeti.InformationTheory.Coding.Additive.Equivalence
public import TauCeti.InformationTheory.Coding.Tetracode
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Coding.Weight.Divisibility

/-!
# Classification of Small Binary and Ternary Linear Codes

This module formalizes the finite-field code uniqueness, classification, automorphism, and
cyclicity results used in Section 6.1 and Section 6.2 of Altaf Alshuhail, Rowena Alma Betty, and
Lucky Galvez, *Duality of Codes over Non-unital Rings of Order Six* (`arXiv:2502.18069v1`).

Specifically, we establish:
1. Uniqueness up to permutation equivalence of binary self-dual linear codes of lengths $n = 2, 4,
   6$, with canonical representatives `binSD2`, `binSD4`, and `binSD6`, together with their
   dimensions, cyclicity properties, and the exact characterization and order $8$ of the
   permutation automorphism group of `binSD4`.
2. Complete classification of ternary $[2, 1]$ linear codes up to permutation equivalence into the
   three pairwise inequivalent classes `ter2_10`, `ter2_11`, and `ter2_12`, together with their
   cyclicity properties (in particular, `ter2_10` is not cyclic whereas `ter2_11` and `ter2_12`
   are cyclic).
3. Uniqueness up to permutation equivalence of ternary self-dual linear codes of length $4$ (every
   such code is permutation equivalent to `TauCeti.tetracode`), and the fact that no nonzero
   self-orthogonal (hence no self-dual) ternary linear code of length $4$ is cyclic.

## Main declarations

* `Papers.arxiv_2502_18069.binSD2`, `Papers.arxiv_2502_18069.binSD4`,
  `Papers.arxiv_2502_18069.binSD6`: canonical binary self-dual codes of lengths $2, 4, 6$.
* `Papers.arxiv_2502_18069.isPermutationEquivalent_binSD2_of_isSelfDual`,
  `Papers.arxiv_2502_18069.isPermutationEquivalent_binSD4_of_isSelfDual`,
  `Papers.arxiv_2502_18069.isPermutationEquivalent_binSD6_of_isSelfDual`: uniqueness of binary
  self-dual codes of lengths $2, 4, 6$ up to permutation equivalence.
* `Papers.arxiv_2502_18069.mem_permutationAut_binSD4_iff`,
  `Papers.arxiv_2502_18069.card_permutationAut_binSD4`: exact description and order $8$ of
  $\mathrm{Aut}(\mathcal{C}_a)$ for the binary self-dual code of length $4$.
* `Papers.arxiv_2502_18069.ter2_10`, `Papers.arxiv_2502_18069.ter2_11`,
  `Papers.arxiv_2502_18069.ter2_12`,
  `Papers.arxiv_2502_18069.isPermutationEquivalent_ter2_of_finrank_eq_one`: classification of
  ternary $[2, 1]$ codes into three pairwise permutation inequivalent classes and their cyclicity.
* `Papers.arxiv_2502_18069.isPermutationEquivalent_tetracode_of_isSelfDual`,
  `Papers.arxiv_2502_18069.not_isCyclicCode_of_isSelfDual_ternary_four`: uniqueness of the
  ternary self-dual code of length $4$ (the tetracode) up to permutation equivalence and
  non-cyclicity of ternary self-dual codes of length $4$.

## Source correspondence

* Section 6.1 (lengths $n = 2, 4, 6$): `binSD2`, `binSD4`, `binSD6`, their self-duality,
  uniqueness up to permutation equivalence, cyclicity, `Aut(binSD4)`, and the ternary $[2, 1]$
  codes `ter2_10`, `ter2_11`, `ter2_12`.
* Section 6.2 (length $n = 4$): `isPermutationEquivalent_tetracode_of_isSelfDual` and
  `not_isCyclicCode_of_isSelfDual_ternary_four`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2502_18069

/-! ### General reindexing and small-field linear-code helpers -/

private theorem isSelfOrthogonal_reindex {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    {C : TauCeti.LinearCode F ι} (hC : C.IsSelfOrthogonal) (e : κ ≃ ι) :
    (TauCeti.reindex C e).IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff] at hC ⊢
  intro y₁ hy₁ y₂ hy₂
  obtain ⟨x₁, hx₁, h₁⟩ := TauCeti.mem_reindex.mp hy₁
  obtain ⟨x₂, hx₂, h₂⟩ := TauCeti.mem_reindex.mp hy₂
  have hdot : y₁ ⬝ᵥ y₂ = x₁ ⬝ᵥ x₂ := by
    simp only [dotProduct]
    calc
      ∑ j : κ, y₁ j * y₂ j = ∑ j : κ, x₁ (e j) * x₂ (e j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [h₁ j, h₂ j]
      _ = ∑ i : ι, x₁ i * x₂ i := e.sum_comp fun i ↦ x₁ i * x₂ i
  rw [hdot]
  exact hC x₁ hx₁ x₂ hx₂

private theorem isSelfDual_reindex {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    {C : TauCeti.LinearCode F ι} (hC : C.IsSelfDual) (e : κ ≃ ι) :
    (TauCeti.reindex C e).IsSelfDual := by
  rw [Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq]
  refine ⟨isSelfOrthogonal_reindex hC.isSelfOrthogonal e, ?_⟩
  rw [TauCeti.finrank_reindex, Fintype.card_congr e]
  exact hC.two_mul_finrank_eq_card

private theorem isPermutationEquivalent_of_reindex_eq {F ι κ : Type*} [Field F]
    {C : TauCeti.LinearCode F ι} {D : TauCeti.LinearCode F κ} {e : κ ≃ ι}
    (h : TauCeti.reindex C e = D) : TauCeti.IsPermutationEquivalent C D := by
  simpa [h] using (TauCeti.isPermutationEquivalent_reindex C e).symm

private theorem comp_mem_reindex {F ι κ : Type*} [Field F] {C : TauCeti.LinearCode F ι}
    {x : ι → F} (hx : x ∈ C) (e : κ ≃ ι) : x ∘ e ∈ TauCeti.reindex C e :=
  TauCeti.mem_reindex.mpr ⟨x, hx, fun _ ↦ rfl⟩

private theorem reindex_span_le {F ι κ : Type*} [Field F] {s : Set (ι → F)}
    {D : TauCeti.LinearCode F κ} {e : κ ≃ ι} (h : ∀ x ∈ s, x ∘ e ∈ D) :
    TauCeti.reindex (Submodule.span F s) e ≤ D := by
  rw [TauCeti.reindex_def, Submodule.map_le_iff_le_comap, Submodule.span_le]
  exact fun x hx ↦ h x hx

private theorem zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  revert x hx; decide

private theorem zmod_two_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  revert x y; decide

private theorem hammingNorm_eq_card_filter {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (v : Fin n → α) : hammingNorm v = (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).card :=
  rfl

private theorem hammingNorm_le_fin {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (v : Fin n → α) : hammingNorm v ≤ n := by
  rw [hammingNorm_eq_card_filter]
  simpa [Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0)

private theorem eq_one_of_hammingNorm_eq {n : ℕ} {v : Fin n → ZMod 2}
    (hv : hammingNorm v = n) : v = 1 := by
  rw [hammingNorm_eq_card_filter] at hv
  have hge :
      (Finset.univ : Finset (Fin n)).card ≤
        (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).card := by
    simpa [Fintype.card_fin] using hv.ge
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hge
  ext i
  have hi : i ∈ Finset.univ.filter fun j : Fin n ↦ v j ≠ 0 := hfilt.symm ▸ Finset.mem_univ i
  exact zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hi).2

private theorem hammingNorm_add_one_zmod_two {n : ℕ} (v : Fin n → ZMod 2) :
    hammingNorm (v + 1) = n - hammingNorm v := by
  have hcompl :
      (Finset.univ.filter fun i : Fin n ↦ (v + 1) i ≠ 0) =
        (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0)ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not,
      Pi.add_apply, Pi.one_apply]
    generalize v i = a
    revert a; decide
  rw [hammingNorm_eq_card_filter, hcompl, Finset.card_compl, Fintype.card_fin,
    ← hammingNorm_eq_card_filter]

private theorem exists_mem_ne_zero_ne_one {n : ℕ} {C : BinaryCode n}
    (hcard : 2 < Nat.card C) : ∃ v ∈ C, v ≠ 0 ∧ v ≠ (1 : Fin n → ZMod 2) := by
  classical
  by_contra h
  push Not at h
  let f : C → Bool := fun x ↦ decide ((x : Fin n → ZMod 2) = 0)
  have hf : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    dsimp only
    by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
    · exact hx0.trans hy0.symm
    · simp [f, hx0, hy0] at hxy
    · simp [f, hx0, hy0] at hxy
    · exact (h x hx hx0).trans (h y hy hy0).symm
  have hle : Nat.card C ≤ 2 := by
    simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hf
  omega

/-! ### Part 1: Binary self-dual codes of lengths $n = 2, 4, 6$ -/

/-- The canonical binary self-dual code of length $2$, generated by $(1, 1)$. -/
def binSD2 : BinaryCode 2 := Submodule.span (ZMod 2) {![1, 1]}

/-- Unfolding lemma for `binSD2`. -/
theorem binSD2_def : binSD2 = Submodule.span (ZMod 2) {![1, 1]} := rfl

/-- Membership characterization for `binSD2`: $v \in \mathrm{binSD2}$ iff $v_0 = v_1$. -/
@[simp]
theorem mem_binSD2_iff (v : Fin 2 → ZMod 2) : v ∈ binSD2 ↔ v 0 = v 1 := by
  rw [binSD2_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp, fun h ↦ ⟨v 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [h]

/-- `binSD2` is self-dual. -/
theorem isSelfDual_binSD2 : binSD2.IsSelfDual := by
  rw [Submodule.isSelfDual_iff]
  ext v
  rw [binSD2_def, Submodule.mem_euclideanDual_span]
  simp only [Set.mem_singleton_iff, forall_eq, ← binSD2_def, mem_binSD2_iff,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  exact (zmod_two_add_eq_zero_iff (v 0) (v 1)).symm

/-- `binSD2` has dimension $1$ over $\mathbb{F}_2$. -/
theorem finrank_binSD2 : Module.finrank (ZMod 2) binSD2 = 1 := by
  have h := isSelfDual_binSD2.two_mul_finrank_eq_card
  rw [Fintype.card_fin] at h; omega

/-- `binSD2` is a cyclic binary code. -/
theorem isCyclicCode_binSD2 : TauCeti.IsCyclicCode binSD2 := by
  rw [TauCeti.isCyclicCode_iff]
  intro v hv
  rw [mem_binSD2_iff] at hv ⊢
  have h0 : TauCeti.cyclicShift (ZMod 2) 2 v 0 = v 1 := TauCeti.cyclicShift_apply_zero v
  have h1 : TauCeti.cyclicShift (ZMod 2) 2 v 1 = v 0 := TauCeti.cyclicShift_apply_succ v 0
  rw [h0, h1, hv]

/-- Every binary self-dual code of length $2$ equals `binSD2`. -/
theorem eq_binSD2_of_isSelfDual (C : BinaryCode 2) (hC : C.IsSelfDual) : C = binSD2 := by
  have hle : binSD2 ≤ C := by
    rw [binSD2_def, Submodule.span_le, Set.singleton_subset_iff]
    have h1 : (1 : Fin 2 → ZMod 2) ∈ C := TauCeti.BinaryCode.one_mem_of_isSelfDual hC
    exact (show (![1, 1] : Fin 2 → ZMod 2) = 1 by ext i; fin_cases i <;> rfl) ▸ h1
  have hdim : Module.finrank (ZMod 2) C = 1 := by
    have h := hC.two_mul_finrank_eq_card; rw [Fintype.card_fin] at h; omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_binSD2, hdim])).symm

/-- Every binary self-dual code of length $2$ is permutation equivalent to `binSD2`. -/
theorem isPermutationEquivalent_binSD2_of_isSelfDual (C : BinaryCode 2) (hC : C.IsSelfDual) :
    TauCeti.IsPermutationEquivalent C binSD2 :=
  eq_binSD2_of_isSelfDual C hC ▸ TauCeti.IsPermutationEquivalent.refl binSD2

/-- The canonical binary self-dual code of length $4$, generated by
$(1, 0, 1, 0)$ and $(0, 1, 0, 1)$. -/
def binSD4 : BinaryCode 4 := Submodule.span (ZMod 2) {![1, 0, 1, 0], ![0, 1, 0, 1]}

/-- Unfolding lemma for `binSD4`. -/
theorem binSD4_def : binSD4 = Submodule.span (ZMod 2) {![1, 0, 1, 0], ![0, 1, 0, 1]} := rfl

/-- Membership characterization for `binSD4`: $v \in \mathrm{binSD4}$ iff $v_0 = v_2$ and
$v_1 = v_3$. -/
@[simp]
theorem mem_binSD4_iff (v : Fin 4 → ZMod 2) : v ∈ binSD4 ↔ v 0 = v 2 ∧ v 1 = v 3 := by
  rw [binSD4_def, Submodule.mem_span_pair]
  refine ⟨fun ⟨a, b, h⟩ ↦ by subst h; simp, fun ⟨h02, h13⟩ ↦ ⟨v 0, v 1, ?_⟩⟩
  ext i; fin_cases i <;> simp [h02, h13]

/-- `binSD4` is self-dual. -/
theorem isSelfDual_binSD4 : binSD4.IsSelfDual := by
  rw [Submodule.isSelfDual_iff]
  ext v
  rw [binSD4_def, Submodule.mem_euclideanDual_span]
  have hd1 : (![1, 0, 1, 0] : Fin 4 → ZMod 2) ⬝ᵥ v = v 0 + v 2 := by
    simp [dotProduct, Fin.sum_univ_four]
  have hd2 : (![0, 1, 0, 1] : Fin 4 → ZMod 2) ⬝ᵥ v = v 1 + v 3 := by
    simp [dotProduct, Fin.sum_univ_four]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    ← binSD4_def, mem_binSD4_iff, hd1, hd2, zmod_two_add_eq_zero_iff]

/-- `binSD4` has dimension $2$ over $\mathbb{F}_2$. -/
theorem finrank_binSD4 : Module.finrank (ZMod 2) binSD4 = 2 := by
  have h := isSelfDual_binSD4.two_mul_finrank_eq_card
  rw [Fintype.card_fin] at h; omega

/-- `binSD4` is a cyclic binary code. -/
theorem isCyclicCode_binSD4 : TauCeti.IsCyclicCode binSD4 := by
  rw [TauCeti.isCyclicCode_iff]
  intro v hv
  rw [mem_binSD4_iff] at hv ⊢
  have h0 : TauCeti.cyclicShift (ZMod 2) 4 v 0 = v 3 := TauCeti.cyclicShift_apply_zero v
  have h1 : TauCeti.cyclicShift (ZMod 2) 4 v 1 = v 0 := TauCeti.cyclicShift_apply_succ v 0
  have h2 : TauCeti.cyclicShift (ZMod 2) 4 v 2 = v 1 := TauCeti.cyclicShift_apply_succ v 1
  have h3 : TauCeti.cyclicShift (ZMod 2) 4 v 3 = v 2 := TauCeti.cyclicShift_apply_succ v 2
  rw [h0, h1, h2, h3]
  exact ⟨hv.2.symm, hv.1⟩

/-- Every binary self-dual code of length $4$ is permutation equivalent to `binSD4`. -/
theorem isPermutationEquivalent_binSD4_of_isSelfDual (C : BinaryCode 4) (hC : C.IsSelfDual) :
    TauCeti.IsPermutationEquivalent C binSD4 := by
  have hdim : Module.finrank (ZMod 2) C = 2 := by
    have h := hC.two_mul_finrank_eq_card; rw [Fintype.card_fin] at h; omega
  have hcard : Nat.card C = 4 := by rw [natCard_linearCode_zmod, hdim]; decide
  have h1 : (1 : Fin 4 → ZMod 2) ∈ C := TauCeti.BinaryCode.one_mem_of_isSelfDual hC
  obtain ⟨v, hvC, hv0, hv1⟩ := exists_mem_ne_zero_ne_one (by omega : 2 < Nat.card C)
  have heven : Even (hammingNorm v) :=
    TauCeti.BinaryCode.isEven_iff.mp
      (TauCeti.BinaryCode.isEven_of_isSelfOrthogonal hC.isSelfOrthogonal) v hvC
  have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv0
  have hlt : hammingNorm v < 4 :=
    lt_of_le_of_ne (hammingNorm_le_fin v) fun heq ↦ hv1 (eq_one_of_hammingNorm_eq heq)
  have hwt : hammingNorm v = 2 := by obtain ⟨k, hk⟩ := heven; omega
  obtain ⟨i₀, i₂, h02, hsupp⟩ := Finset.card_eq_two.mp hwt
  have hcompl_card : ({i₀, i₂} : Finset (Fin 4))ᶜ.card = 2 := by
    rw [Finset.card_compl, Finset.card_pair h02, Fintype.card_fin]
  obtain ⟨i₁, i₃, h13, hcompl⟩ := Finset.card_eq_two.mp hcompl_card
  have hmem_supp : ∀ i : Fin 4, v i ≠ 0 ↔ i = i₀ ∨ i = i₂ := fun i ↦ by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using Finset.ext_iff.mp hsupp i
  have hmem_compl : ∀ i : Fin 4, i ≠ i₀ ∧ i ≠ i₂ ↔ i = i₁ ∨ i = i₃ := fun i ↦ by
    simpa only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using
      Finset.ext_iff.mp hcompl i
  have h10 : i₁ ≠ i₀ := ((hmem_compl i₁).mpr (Or.inl rfl)).1
  have h12 : i₁ ≠ i₂ := ((hmem_compl i₁).mpr (Or.inl rfl)).2
  have h30 : i₃ ≠ i₀ := ((hmem_compl i₃).mpr (Or.inr rfl)).1
  have h32 : i₃ ≠ i₂ := ((hmem_compl i₃).mpr (Or.inr rfl)).2
  let f : Fin 4 → Fin 4 := ![i₀, i₁, i₂, i₃]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    all_goals grind
  let e : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hv_comp : v ∘ e = ![1, 0, 1, 0] := by
    ext j
    fin_cases j
    · exact zmod_two_eq_one_of_ne_zero ((hmem_supp i₀).mpr (Or.inl rfl))
    · change v i₁ = 0; by_contra hne; rcases (hmem_supp i₁).mp hne with rfl | rfl <;> grind
    · exact zmod_two_eq_one_of_ne_zero ((hmem_supp i₂).mpr (Or.inr rfl))
    · change v i₃ = 0; by_contra hne; rcases (hmem_supp i₃).mp hne with rfl | rfl <;> grind
  have hw_comp : (v + 1) ∘ e = ![0, 1, 0, 1] := by
    ext j
    have hj : v (e j) = (![1, 0, 1, 0] : Fin 4 → ZMod 2) j := congrFun hv_comp j
    simp only [Function.comp_apply, Pi.add_apply, Pi.one_apply, hj]
    fin_cases j <;> decide
  have hle : binSD4 ≤ TauCeti.reindex C e := by
    rw [binSD4_def, Submodule.span_le]
    rintro x (rfl | rfl)
    · exact hv_comp ▸ comp_mem_reindex hvC e
    · exact hw_comp ▸ comp_mem_reindex (C.add_mem hvC h1) e
  have heq : TauCeti.reindex C e = binSD4 :=
    (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_binSD4, TauCeti.finrank_reindex, hdim])).symm
  exact isPermutationEquivalent_of_reindex_eq heq

/-- Exact membership characterization of the permutation automorphism group of `binSD4`:
a permutation $e \in S_4$ preserves `binSD4` if and only if $e(i + 2) = e(i) + 2$ for all
$i \in \mathrm{Fin}\,4$ (equivalently, $e$ preserves the partition $\{\{0, 2\}, \{1, 3\}\}$). -/
theorem mem_permutationAut_binSD4_iff (e : Equiv.Perm (Fin 4)) :
    e ∈ TauCeti.AdditiveCode.permutationAut binSD4.toAddSubgroup ↔
      ∀ i : Fin 4, e (i + 2) = e i + 2 := by
  have hmem_iff : ∀ v : Fin 4 → ZMod 2, v ∈ binSD4 ↔ ∀ i : Fin 4, v (i + 2) = v i := by
    intro v
    rw [mem_binSD4_iff]
    refine ⟨fun ⟨h02, h13⟩ i ↦ ?_, fun h ↦ ⟨(h 0).symm, (h 1).symm⟩⟩
    fin_cases i
    · exact h02.symm
    · exact h13.symm
    · exact h02
    · exact h13
  rw [TauCeti.AdditiveCode.mem_permutationAut]
  constructor
  · intro he
    have hcomp : ∀ v ∈ binSD4, v ∘ e ∈ binSD4 := fun v hv ↦ by
      have hv' : v ∈ TauCeti.AdditiveCode.reindex binSD4.toAddSubgroup e.symm := he.symm ▸ hv
      simpa [Equiv.symm_symm] using TauCeti.AdditiveCode.mem_reindex.mp hv'
    let u : Fin 4 → ZMod 2 := ![1, 0, 1, 0]
    have hue := (hmem_iff (u ∘ e)).mp (hcomp u ((mem_binSD4_iff u).mpr ⟨rfl, rfl⟩))
    intro i
    have hne : e (i + 2) ≠ e i := fun h ↦ by
      have hi := e.injective h; fin_cases i <;> contradiction
    have hval : u (e (i + 2)) = u (e i) := hue i
    generalize e i = a at hne hval ⊢
    generalize e (i + 2) = b at hne hval ⊢
    revert a b hne hval; decide
  · intro h
    ext v
    rw [TauCeti.AdditiveCode.mem_reindex, Equiv.symm_symm]
    change v ∘ e ∈ binSD4 ↔ v ∈ binSD4
    rw [hmem_iff, hmem_iff]
    refine ⟨fun hv i ↦ ?_, fun hv i ↦ by simpa [h i] using hv (e i)⟩
    have h1 := hv (e.symm i)
    simp only [Function.comp_apply, h, Equiv.apply_symm_apply] at h1
    exact h1

/-- Simplified single-condition characterization of `Aut(binSD4)`: a permutation $e \in S_4$
lies in `Aut(binSD4)` if and only if $e(2) = e(0) + 2$. -/
theorem mem_permutationAut_binSD4_iff_apply_two (e : Equiv.Perm (Fin 4)) :
    e ∈ TauCeti.AdditiveCode.permutationAut binSD4.toAddSubgroup ↔ e 2 = e 0 + 2 := by
  rw [mem_permutationAut_binSD4_iff]
  refine ⟨fun h ↦ h 0, fun h02 i ↦ ?_⟩
  have h20 : e 0 = e 2 + 2 := by rw [h02]; generalize e 0 = a; revert a; decide
  have h13 : e 3 = e 1 + 2 := by
    have h10 : e 1 ≠ e 0 := e.injective.ne (by decide)
    have h12 : e 1 ≠ e 2 := e.injective.ne (by decide)
    have h30 : e 3 ≠ e 0 := e.injective.ne (by decide)
    have h31 : e 3 ≠ e 1 := e.injective.ne (by decide)
    have h32 : e 3 ≠ e 2 := e.injective.ne (by decide)
    rw [h02] at h12 h32
    generalize e 0 = a at h10 h12 h30 h32
    generalize e 1 = b at h10 h12 h31 ⊢
    generalize e 3 = c at h30 h31 h32 ⊢
    revert a b c h10 h12 h30 h31 h32; decide
  have h31' : e 1 = e 3 + 2 := by rw [h13]; generalize e 1 = b; revert b; decide
  fin_cases i
  · exact h02
  · exact h13
  · exact h20
  · exact h31'

/-- Explicit dihedral bijection between $\mathrm{Fin}\,4 \times \mathrm{Bool}$ and
`TauCeti.AdditiveCode.permutationAut binSD4.toAddSubgroup`. -/
def permutationAutBinSD4Equiv :
    Fin 4 × Bool ≃ TauCeti.AdditiveCode.permutationAut binSD4.toAddSubgroup where
  toFun ab :=
    ⟨{ toFun := fun i ↦ if ab.2 then ab.1 + i else ab.1 - i
       invFun := fun j ↦ if ab.2 then j - ab.1 else ab.1 - j
       left_inv := fun i ↦ by cases ab.2 <;> simp
       right_inv := fun j ↦ by cases ab.2 <;> simp },
      (mem_permutationAut_binSD4_iff _).mpr fun i ↦ by
        rcases ab with ⟨a, b⟩; revert a b i; decide⟩
  invFun e := (e.1 0, decide (e.1 1 = e.1 0 + 1))
  left_inv ab := by rcases ab with ⟨a, b⟩; revert a b; decide
  right_inv e := by
    rcases e with ⟨e, he⟩
    have hcomm := (mem_permutationAut_binSD4_iff e).mp he
    apply Subtype.ext
    refine Equiv.ext fun i ↦ ?_
    change (if decide (e 1 = e 0 + 1) then e 0 + i else e 0 - i) = e i
    have h02 : e 2 = e 0 + 2 := hcomm 0
    have h13 : e 3 = e 1 + 2 := hcomm 1
    have h10 : e 1 ≠ e 0 := e.injective.ne (by decide)
    have h12 : e 1 ≠ e 0 + 2 := h02 ▸ e.injective.ne (by decide)
    match i with
    | ⟨0, _⟩ => split_ifs <;> simp
    | ⟨1, _⟩ =>
      change (if decide (e 1 = e 0 + 1) then e 0 + 1 else e 0 - 1) = e 1
      generalize e 0 = a at h10 h12 ⊢
      generalize e 1 = b at h10 h12 ⊢
      revert a b h10 h12; decide
    | ⟨2, _⟩ =>
      change (if decide (e 1 = e 0 + 1) then e 0 + 2 else e 0 - 2) = e 2
      rw [h02]
      generalize e 0 = a
      generalize decide (e 1 = a + 1) = b
      revert a b; decide
    | ⟨3, _⟩ =>
      change (if decide (e 1 = e 0 + 1) then e 0 + 3 else e 0 - 3) = e 3
      rw [h13]
      generalize e 0 = a at h10 h12 ⊢
      generalize e 1 = b at h10 h12 ⊢
      revert a b h10 h12; decide

/-- `Fintype` instance on `Aut(binSD4)` induced by `permutationAutBinSD4Equiv`. -/
instance instFintypePermutationAutBinSD4 :
    Fintype (TauCeti.AdditiveCode.permutationAut binSD4.toAddSubgroup) :=
  Fintype.ofEquiv (Fin 4 × Bool) permutationAutBinSD4Equiv

/-- The permutation automorphism group of `binSD4` has order $8$ (it is isomorphic to $D_4$). -/
theorem card_permutationAut_binSD4 :
    Fintype.card (TauCeti.AdditiveCode.permutationAut binSD4.toAddSubgroup) = 8 := by
  rw [← Fintype.card_congr permutationAutBinSD4Equiv, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]

/-- `Nat.card` form of the order of `Aut(binSD4)`. -/
theorem natCard_permutationAut_binSD4 :
    Nat.card (TauCeti.AdditiveCode.permutationAut binSD4.toAddSubgroup) = 8 := by
  rw [Nat.card_eq_fintype_card]
  exact card_permutationAut_binSD4

/-- The canonical binary self-dual code of length $6$, generated by
$(1, 0, 0, 0, 0, 1)$, $(0, 1, 0, 0, 1, 0)$, and $(0, 0, 1, 1, 0, 0)$. -/
def binSD6 : BinaryCode 6 :=
  Submodule.span (ZMod 2) {![1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0], ![0, 0, 1, 1, 0, 0]}

/-- Unfolding lemma for `binSD6`. -/
theorem binSD6_def :
    binSD6 =
      Submodule.span (ZMod 2) {![1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0], ![0, 0, 1, 1, 0, 0]} :=
  rfl

/-- Membership characterization for `binSD6`: $v \in \mathrm{binSD6}$ iff
$v_0 = v_5$, $v_1 = v_4$, and $v_2 = v_3$. -/
@[simp]
theorem mem_binSD6_iff (v : Fin 6 → ZMod 2) :
    v ∈ binSD6 ↔ v 0 = v 5 ∧ v 1 = v 4 ∧ v 2 = v 3 := by
  constructor
  · intro hv
    rw [binSD6_def] at hv
    refine Submodule.span_induction ?_ ⟨rfl, rfl, rfl⟩ ?_ ?_ hv
    · rintro x (rfl | rfl | rfl) <;> decide
    · rintro x y _ _ ⟨hx0, hx1, hx2⟩ ⟨hy0, hy1, hy2⟩
      exact ⟨by simp [hx0, hy0], by simp [hx1, hy1], by simp [hx2, hy2]⟩
    · rintro c x _ ⟨hx0, hx1, hx2⟩
      exact ⟨by simp [hx0], by simp [hx1], by simp [hx2]⟩
  · rintro ⟨h05, h14, h23⟩
    have hv_eq :
        v = v 0 • (![1, 0, 0, 0, 0, 1] : Fin 6 → ZMod 2) +
          (v 1 • (![0, 1, 0, 0, 1, 0] : Fin 6 → ZMod 2) +
            v 2 • (![0, 0, 1, 1, 0, 0] : Fin 6 → ZMod 2)) := by
      ext i; fin_cases i <;> simp [h05, h14, h23]
    rw [hv_eq, binSD6_def]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

/-- `binSD6` is self-dual. -/
theorem isSelfDual_binSD6 : binSD6.IsSelfDual := by
  rw [Submodule.isSelfDual_iff]
  ext v
  rw [binSD6_def, Submodule.mem_euclideanDual_span]
  have hd1 : (![1, 0, 0, 0, 0, 1] : Fin 6 → ZMod 2) ⬝ᵥ v = v 0 + v 5 := by
    simp [dotProduct, Fin.sum_univ_six]
  have hd2 : (![0, 1, 0, 0, 1, 0] : Fin 6 → ZMod 2) ⬝ᵥ v = v 1 + v 4 := by
    simp [dotProduct, Fin.sum_univ_six]
  have hd3 : (![0, 0, 1, 1, 0, 0] : Fin 6 → ZMod 2) ⬝ᵥ v = v 2 + v 3 := by
    simp [dotProduct, Fin.sum_univ_six]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    ← binSD6_def, mem_binSD6_iff, hd1, hd2, hd3, zmod_two_add_eq_zero_iff]

/-- `binSD6` has dimension $3$ over $\mathbb{F}_2$. -/
theorem finrank_binSD6 : Module.finrank (ZMod 2) binSD6 = 3 := by
  have h := isSelfDual_binSD6.two_mul_finrank_eq_card
  rw [Fintype.card_fin] at h; omega

/-- Projection of $\mathbb{F}_2^6$ onto its four middle coordinates $(1, 2, 3, 4)$. -/
private def projMid4 : (Fin 6 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun v j := v ⟨j.1 + 1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Underlying map extending a permutation of $\mathrm{Fin}\,4$ to $\mathrm{Fin}\,6$ by fixing
$0$ and $5$ and acting on the middle four coordinates $\{1, 2, 3, 4\}$. -/
private def liftFun4To6 (p : Equiv.Perm (Fin 4)) : Fin 6 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => ⟨(p 0).1 + 1, by omega⟩
  | ⟨2, _⟩ => ⟨(p 1).1 + 1, by omega⟩
  | ⟨3, _⟩ => ⟨(p 2).1 + 1, by omega⟩
  | ⟨4, _⟩ => ⟨(p 3).1 + 1, by omega⟩
  | ⟨5, _⟩ => 5

private theorem liftFun4To6_mid (p : Equiv.Perm (Fin 4)) (j : Fin 4) :
    liftFun4To6 p ⟨j.1 + 1, by omega⟩ = ⟨(p j).1 + 1, by omega⟩ := by
  fin_cases j <;> rfl

/-- Extension of a permutation of $\mathrm{Fin}\,4$ to $\mathrm{Fin}\,6$ fixing $0$ and $5$. -/
private def liftPerm4To6 (p : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) where
  toFun := liftFun4To6 p
  invFun := liftFun4To6 p.symm
  left_inv j := by
    fin_cases j
    · rfl
    · simpa [liftFun4To6] using (liftFun4To6_mid p.symm (p 0)).trans (by simp)
    · simpa [liftFun4To6] using (liftFun4To6_mid p.symm (p 1)).trans (by simp)
    · simpa [liftFun4To6] using (liftFun4To6_mid p.symm (p 2)).trans (by simp)
    · simpa [liftFun4To6] using (liftFun4To6_mid p.symm (p 3)).trans (by simp)
    · rfl
  right_inv j := by
    fin_cases j
    · rfl
    · simpa [liftFun4To6] using (liftFun4To6_mid p (p.symm 0)).trans (by simp)
    · simpa [liftFun4To6] using (liftFun4To6_mid p (p.symm 1)).trans (by simp)
    · simpa [liftFun4To6] using (liftFun4To6_mid p (p.symm 2)).trans (by simp)
    · simpa [liftFun4To6] using (liftFun4To6_mid p (p.symm 3)).trans (by simp)
    · rfl

/-- Every binary self-dual code of length $6$ is permutation equivalent to `binSD6`. -/
theorem isPermutationEquivalent_binSD6_of_isSelfDual (C : BinaryCode 6) (hC : C.IsSelfDual) :
    TauCeti.IsPermutationEquivalent C binSD6 := by
  classical
  have hdim : Module.finrank (ZMod 2) C = 3 := by
    have h := hC.two_mul_finrank_eq_card; rw [Fintype.card_fin] at h; omega
  have hcard : Nat.card C = 8 := by rw [natCard_linearCode_zmod, hdim]; decide
  have h1 : (1 : Fin 6 → ZMod 2) ∈ C := TauCeti.BinaryCode.one_mem_of_isSelfDual hC
  obtain ⟨v, hvC, hv0, hv1⟩ := exists_mem_ne_zero_ne_one (by omega : 2 < Nat.card C)
  have heven : Even (hammingNorm v) :=
    TauCeti.BinaryCode.isEven_iff.mp
      (TauCeti.BinaryCode.isEven_of_isSelfOrthogonal hC.isSelfOrthogonal) v hvC
  have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv0
  have hlt : hammingNorm v < 6 :=
    lt_of_le_of_ne (hammingNorm_le_fin v) fun heq ↦ hv1 (eq_one_of_hammingNorm_eq heq)
  have hex_wt2 : ∃ u ∈ C, hammingNorm u = 2 := by
    obtain ⟨k, hk⟩ := heven
    rcases (by omega : hammingNorm v = 2 ∨ hammingNorm v = 4) with h2 | h4
    · exact ⟨v, hvC, h2⟩
    · exact ⟨v + 1, C.add_mem hvC h1, by rw [hammingNorm_add_one_zmod_two, h4]⟩
  obtain ⟨u, huC, hu_wt⟩ := hex_wt2
  obtain ⟨i₀, i₅, h05, hsupp⟩ := Finset.card_eq_two.mp hu_wt
  have hcompl_card : Fintype.card ↥(({i₀, i₅} : Finset (Fin 6))ᶜ) = 4 := by
    rw [Fintype.card_coe, Finset.card_compl, Finset.card_pair h05, Fintype.card_fin]
  let g : Fin 4 ≃ ↥(({i₀, i₅} : Finset (Fin 6))ᶜ) := (Fintype.equivFinOfCardEq hcompl_card).symm
  let f₀ : Fin 6 → Fin 6
    | ⟨0, _⟩ => i₀
    | ⟨1, _⟩ => (g 0).1
    | ⟨2, _⟩ => (g 1).1
    | ⟨3, _⟩ => (g 2).1
    | ⟨4, _⟩ => (g 3).1
    | ⟨5, _⟩ => i₅
  have hmem_supp : ∀ i : Fin 6, u i ≠ 0 ↔ i = i₀ ∨ i = i₅ := fun i ↦ by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using Finset.ext_iff.mp hsupp i
  have hg_ne : ∀ k : Fin 4, (g k).1 ≠ i₀ ∧ (g k).1 ≠ i₅ := fun k ↦ by
    simpa only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using (g k).2
  have hg_inj : ∀ k l : Fin 4, (g k).1 = (g l).1 → k = l :=
    fun k l h ↦ g.injective (Subtype.ext h)
  have hf₀_inj : Function.Injective f₀ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [f₀] at hab
    all_goals first
      | rfl | exact (h05 hab).elim | exact (h05 hab.symm).elim
      | exact ((hg_ne _).1 hab).elim | exact ((hg_ne _).1 hab.symm).elim
      | exact ((hg_ne _).2 hab).elim | exact ((hg_ne _).2 hab.symm).elim
      | (have := hg_inj _ _ hab; contradiction)
  let e₀ : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective f₀ (Finite.injective_iff_bijective.mp hf₀_inj)
  let C₀ : BinaryCode 6 := TauCeti.reindex C e₀
  have hC₀_sd : C₀.IsSelfDual := isSelfDual_reindex hC e₀
  have hC₀_dim : Module.finrank (ZMod 2) C₀ = 3 := by rw [TauCeti.finrank_reindex, hdim]
  let u₀ : Fin 6 → ZMod 2 := ![1, 0, 0, 0, 0, 1]
  have hu₀_eq : u ∘ e₀ = u₀ := by
    have hg0 : ∀ k : Fin 4, u (g k).1 = 0 := fun k ↦ by
      by_contra hne; rcases (hmem_supp _).mp hne with h | h
      · exact (hg_ne k).1 h
      · exact (hg_ne k).2 h
    ext j; fin_cases j
    · exact zmod_two_eq_one_of_ne_zero ((hmem_supp i₀).mpr (Or.inl rfl))
    · exact hg0 0
    · exact hg0 1
    · exact hg0 2
    · exact hg0 3
    · exact zmod_two_eq_one_of_ne_zero ((hmem_supp i₅).mpr (Or.inr rfl))
  have hu₀_mem : u₀ ∈ C₀ := hu₀_eq ▸ comp_mem_reindex huC e₀
  have h05_of_orth : ∀ {M : BinaryCode 6}, M.IsSelfOrthogonal → u₀ ∈ M →
      ∀ w ∈ M, w 0 = w 5 := fun hM huM w hw ↦ by
    have hdot := Submodule.isSelfOrthogonal_iff.mp hM u₀ huM w hw
    have hd : u₀ ⬝ᵥ w = w 0 + w 5 := by simp [u₀, dotProduct, Fin.sum_univ_six]
    rw [hd, zmod_two_add_eq_zero_iff] at hdot
    exact hdot
  have hC₀_05 : ∀ w ∈ C₀, w 0 = w 5 := h05_of_orth hC₀_sd.isSelfOrthogonal hu₀_mem
  let D : BinaryCode 4 := C₀.map projMid4
  have hD_orth : D.IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff]
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
    have hdot := Submodule.isSelfOrthogonal_iff.mp hC₀_sd.isSelfOrthogonal w₁ hw₁ w₂ hw₂
    have hzero : w₁ 5 * w₂ 5 + w₁ 5 * w₂ 5 = 0 := (zmod_two_add_eq_zero_iff _ _).mpr rfl
    simp only [dotProduct, Fin.sum_univ_six, Fin.sum_univ_four, projMid4, LinearMap.coe_mk,
      AddHom.coe_mk] at hdot ⊢
    rw [hC₀_05 w₁ hw₁, hC₀_05 w₂ hw₂] at hdot
    have hrearr :
        w₁ 5 * w₂ 5 + w₁ 1 * w₂ 1 + w₁ 2 * w₂ 2 + w₁ 3 * w₂ 3 + w₁ 4 * w₂ 4 + w₁ 5 * w₂ 5 =
          (w₁ 5 * w₂ 5 + w₁ 5 * w₂ 5) +
            (w₁ 1 * w₂ 1 + w₁ 2 * w₂ 2 + w₁ 3 * w₂ 3 + w₁ 4 * w₂ 4) := by ring
    rw [hrearr, hzero, zero_add] at hdot
    exact hdot
  have hker_eq : LinearMap.ker (projMid4.domRestrict C₀) =
      Submodule.span (ZMod 2) {⟨u₀, hu₀_mem⟩} := by
    ext ⟨w, hw⟩
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨fun hker ↦ ⟨w 0, Subtype.ext ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    · ext i
      have h05w := hC₀_05 w hw
      have h1 : w 1 = 0 := congrFun hker 0
      have h2 : w 2 = 0 := congrFun hker 1
      have h3 : w 3 = 0 := congrFun hker 2
      have h4 : w 4 = 0 := congrFun hker 3
      fin_cases i <;> simp [u₀, h05w, h1, h2, h3, h4]
    · have hweq : w = c • u₀ := congrArg Subtype.val hc.symm
      ext j; fin_cases j <;> simp [projMid4, hweq, u₀]
  have hD_dim : Module.finrank (ZMod 2) D = 2 := by
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (projMid4.domRestrict C₀)) = 1 := by
      rw [hker_eq]
      exact finrank_span_singleton fun h0 ↦ by
        have := congrFun (congrArg Subtype.val h0) 0; simp [u₀] at this
    have hrn := LinearMap.finrank_range_add_finrank_ker (projMid4.domRestrict C₀)
    have hrange : LinearMap.range (projMid4.domRestrict C₀) = D := by
      ext y; simp [D]
    rw [hrange, hker_dim, hC₀_dim] at hrn; omega
  have hD_sd : D.IsSelfDual := by
    rw [Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq, Fintype.card_fin]
    exact ⟨hD_orth, by omega⟩
  obtain ⟨σ₀, hσ₀⟩ := TauCeti.isPermutationEquivalent_iff.mp
    (isPermutationEquivalent_binSD4_of_isSelfDual D hD_sd)
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap (2 : Fin 4) 3).trans σ₀.symm
  have hDσ : ∀ y : Fin 4 → ZMod 2, y ∈ TauCeti.reindex D σ ↔ y 0 = y 3 ∧ y 1 = y 2 := by
    intro y
    have hre : TauCeti.reindex D σ₀.symm = binSD4 := by simpa [TauCeti.reindex_def] using hσ₀
    rw [show TauCeti.reindex D σ = TauCeti.reindex (TauCeti.reindex D σ₀.symm)
        (Equiv.swap (2 : Fin 4) 3) from (TauCeti.reindex_reindex D σ₀.symm _).symm, hre,
      TauCeti.mem_reindex]
    refine ⟨?_, fun ⟨h03, h12⟩ ↦ ⟨y ∘ Equiv.swap 2 3, ?_, fun j ↦ by simp⟩⟩
    · rintro ⟨x, hx, hxy⟩
      rw [mem_binSD4_iff] at hx
      have h0 : x 0 = y 0 := hxy 0
      have h1 : x 1 = y 1 := hxy 1
      have h2 : x 3 = y 2 := hxy 2
      have h3 : x 2 = y 3 := hxy 3
      exact ⟨by rw [← h0, ← h3, hx.1], by rw [← h1, ← h2, hx.2]⟩
    · rw [mem_binSD4_iff]
      have hs0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
      have hs1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
      exact ⟨by simpa [hs0] using h03, by simpa [hs1] using h12⟩
  let τ : Equiv.Perm (Fin 6) := liftPerm4To6 σ
  let C₁ : BinaryCode 6 := TauCeti.reindex C₀ τ
  have hC₁_sd : C₁.IsSelfDual := isSelfDual_reindex hC₀_sd τ
  have hu₀_C₁ : u₀ ∈ C₁ := by
    have hu₀_mid : ∀ k : Fin 4, u₀ ⟨k.1 + 1, by omega⟩ = 0 := fun k ↦ by fin_cases k <;> rfl
    have heq : u₀ ∘ τ = u₀ := by
      ext j; fin_cases j
      · rfl
      · exact hu₀_mid (σ 0)
      · exact hu₀_mid (σ 1)
      · exact hu₀_mid (σ 2)
      · exact hu₀_mid (σ 3)
      · rfl
    exact heq ▸ comp_mem_reindex hu₀_mem τ
  have hC₁_05 : ∀ w ∈ C₁, w 0 = w 5 := h05_of_orth hC₁_sd.isSelfOrthogonal hu₀_C₁
  have hlift_mid : ∀ y : Fin 4 → ZMod 2, y ∈ TauCeti.reindex D σ →
      ∃ w ∈ C₁, projMid4 w = y := by
    intro y hy
    obtain ⟨x, hxD, hxy⟩ := TauCeti.mem_reindex.mp hy
    obtain ⟨w₀, hw₀, rfl⟩ := Submodule.mem_map.mp hxD
    refine ⟨w₀ ∘ τ, comp_mem_reindex hw₀ τ, ?_⟩
    ext j
    change w₀ (liftFun4To6 σ ⟨j.1 + 1, _⟩) = y j
    rw [liftFun4To6_mid]
    exact hxy j
  obtain ⟨w₁, hw₁C₁, hw₁_mid⟩ := hlift_mid ![1, 0, 0, 1] ((hDσ _).mpr ⟨rfl, rfl⟩)
  obtain ⟨w₂, hw₂C₁, hw₂_mid⟩ := hlift_mid ![0, 1, 1, 0] ((hDσ _).mpr ⟨rfl, rfl⟩)
  have hu₁_C₁ : (![0, 1, 0, 0, 1, 0] : Fin 6 → ZMod 2) ∈ C₁ := by
    have heq : w₁ + w₁ 0 • u₀ = ![0, 1, 0, 0, 1, 0] := by
      have h05w := hC₁_05 w₁ hw₁C₁
      have hm : ∀ j : Fin 4, w₁ ⟨j.1 + 1, by omega⟩ = (![1, 0, 0, 1] : Fin 4 → ZMod 2) j :=
        fun j ↦ congrFun hw₁_mid j
      ext i; fin_cases i
      · simp [u₀, (zmod_two_add_eq_zero_iff (w₁ 0) (w₁ 0)).mpr rfl]
      · simpa [u₀] using hm 0
      · simpa [u₀] using hm 1
      · simpa [u₀] using hm 2
      · simpa [u₀] using hm 3
      · simp [u₀, h05w, (zmod_two_add_eq_zero_iff (w₁ 5) (w₁ 5)).mpr rfl]
    exact heq ▸ C₁.add_mem hw₁C₁ (C₁.smul_mem (w₁ 0) hu₀_C₁)
  have hu₂_C₁ : (![0, 0, 1, 1, 0, 0] : Fin 6 → ZMod 2) ∈ C₁ := by
    have heq : w₂ + w₂ 0 • u₀ = ![0, 0, 1, 1, 0, 0] := by
      have h05w := hC₁_05 w₂ hw₂C₁
      have hm : ∀ j : Fin 4, w₂ ⟨j.1 + 1, by omega⟩ = (![0, 1, 1, 0] : Fin 4 → ZMod 2) j :=
        fun j ↦ congrFun hw₂_mid j
      ext i; fin_cases i
      · simp [u₀, (zmod_two_add_eq_zero_iff (w₂ 0) (w₂ 0)).mpr rfl]
      · simpa [u₀] using hm 0
      · simpa [u₀] using hm 1
      · simpa [u₀] using hm 2
      · simpa [u₀] using hm 3
      · simp [u₀, h05w, (zmod_two_add_eq_zero_iff (w₂ 5) (w₂ 5)).mpr rfl]
    exact heq ▸ C₁.add_mem hw₂C₁ (C₁.smul_mem (w₂ 0) hu₀_C₁)
  have hle : binSD6 ≤ C₁ := by
    rw [binSD6_def, Submodule.span_le]
    rintro x (rfl | rfl | rfl)
    · exact hu₀_C₁
    · exact hu₁_C₁
    · exact hu₂_C₁
  have hC₁_eq : C₁ = binSD6 :=
    (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_binSD6, TauCeti.finrank_reindex, hC₀_dim])).symm
  exact isPermutationEquivalent_of_reindex_eq ((TauCeti.reindex_reindex C e₀ τ).symm.trans hC₁_eq)

/-! ### Part 2: Ternary $[2, 1]$ codes -/

/-- The ternary $[2, 1]$ code generated by $(1, 0)$. -/
def ter2_10 : TernaryCode 2 := Submodule.span (ZMod 3) {![1, 0]}

/-- The ternary $[2, 1]$ code generated by $(1, 1)$. -/
def ter2_11 : TernaryCode 2 := Submodule.span (ZMod 3) {![1, 1]}

/-- The ternary $[2, 1]$ code generated by $(1, 2)$. -/
def ter2_12 : TernaryCode 2 := Submodule.span (ZMod 3) {![1, 2]}

/-- Unfolding lemma for `ter2_10`. -/
theorem ter2_10_def : ter2_10 = Submodule.span (ZMod 3) {![1, 0]} := rfl

/-- Unfolding lemma for `ter2_11`. -/
theorem ter2_11_def : ter2_11 = Submodule.span (ZMod 3) {![1, 1]} := rfl

/-- Unfolding lemma for `ter2_12`. -/
theorem ter2_12_def : ter2_12 = Submodule.span (ZMod 3) {![1, 2]} := rfl

/-- Membership characterization for `ter2_10`: $v \in \mathrm{ter2\_10}$ iff $v_1 = 0$. -/
@[simp]
theorem mem_ter2_10_iff (v : Fin 2 → ZMod 3) : v ∈ ter2_10 ↔ v 1 = 0 := by
  rw [ter2_10_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp, fun h ↦ ⟨v 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [h]

/-- Membership characterization for `ter2_11`: $v \in \mathrm{ter2\_11}$ iff $v_0 = v_1$. -/
@[simp]
theorem mem_ter2_11_iff (v : Fin 2 → ZMod 3) : v ∈ ter2_11 ↔ v 0 = v 1 := by
  rw [ter2_11_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp, fun h ↦ ⟨v 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [h]

/-- Membership characterization for `ter2_12`: $v \in \mathrm{ter2\_12}$ iff $v_0 + v_1 = 0$. -/
@[simp]
theorem mem_ter2_12_iff (v : Fin 2 → ZMod 3) : v ∈ ter2_12 ↔ v 0 + v 1 = 0 := by
  rw [ter2_12_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; revert c; decide, fun h ↦ ⟨v 0, ?_⟩⟩
  ext i
  fin_cases i
  · simp
  · change v 0 * 2 = v 1
    generalize v 0 = a at h ⊢
    generalize v 1 = b at h ⊢
    revert a b h; decide

/-- `ter2_10` has dimension $1$ over $\mathbb{F}_3$. -/
theorem finrank_ter2_10 : Module.finrank (ZMod 3) ter2_10 = 1 :=
  finrank_span_singleton (by decide)

/-- `ter2_11` has dimension $1$ over $\mathbb{F}_3$. -/
theorem finrank_ter2_11 : Module.finrank (ZMod 3) ter2_11 = 1 :=
  finrank_span_singleton (by decide)

/-- `ter2_12` has dimension $1$ over $\mathbb{F}_3$. -/
theorem finrank_ter2_12 : Module.finrank (ZMod 3) ter2_12 = 1 :=
  finrank_span_singleton (by decide)

/-- Complete classification of ternary $[2, 1]$ codes up to permutation equivalence: every
$1$-dimensional ternary code of length $2$ is permutation equivalent to `ter2_10`, `ter2_11`,
or `ter2_12`. -/
theorem isPermutationEquivalent_ter2_of_finrank_eq_one (C : TernaryCode 2)
    (hC : Module.finrank (ZMod 3) C = 1) :
    TauCeti.IsPermutationEquivalent C ter2_10 ∨
      TauCeti.IsPermutationEquivalent C ter2_11 ∨
      TauCeti.IsPermutationEquivalent C ter2_12 := by
  have hne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hC; omega
  obtain ⟨v, hvC, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hspan_eq : Submodule.span (ZMod 3) {v} = C :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvC))
      (by rw [finrank_span_singleton hv0, hC])
  have hcases : v 1 = 0 ∨ v 0 = 0 ∨ v 0 = v 1 ∨ v 0 + v 1 = 0 := by
    generalize v 0 = a; generalize v 1 = b; revert a b; decide
  rcases hcases with hv10 | hv00 | hv11 | hv12
  · left
    have hle : C ≤ ter2_10 := by
      rw [← hspan_eq, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_ter2_10_iff]
      exact hv10
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hC, finrank_ter2_10])) ▸
      TauCeti.IsPermutationEquivalent.refl ter2_10
  · left
    have hle : TauCeti.reindex C (Equiv.swap 0 1) ≤ ter2_10 := by
      rw [← hspan_eq]
      refine reindex_span_le ?_
      rintro x rfl
      rw [mem_ter2_10_iff]
      simpa [Function.comp_apply] using hv00
    exact isPermutationEquivalent_of_reindex_eq
      (Submodule.eq_of_le_of_finrank_eq hle (by rw [TauCeti.finrank_reindex, hC, finrank_ter2_10]))
  · right; left
    have hle : C ≤ ter2_11 := by
      rw [← hspan_eq, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_ter2_11_iff]
      exact hv11
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hC, finrank_ter2_11])) ▸
      TauCeti.IsPermutationEquivalent.refl ter2_11
  · right; right
    have hle : C ≤ ter2_12 := by
      rw [← hspan_eq, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_ter2_12_iff]
      exact hv12
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hC, finrank_ter2_12])) ▸
      TauCeti.IsPermutationEquivalent.refl ter2_12

/-- `ter2_10` and `ter2_11` are not permutation equivalent. -/
theorem not_isPermutationEquivalent_ter2_10_ter2_11 :
    ¬ TauCeti.IsPermutationEquivalent ter2_10 ter2_11 := by
  intro h
  obtain ⟨e, he⟩ := TauCeti.isPermutationEquivalent_iff.mp h.symm
  have h11 : (![1, 1] : Fin 2 → ZMod 3) ∈ ter2_11 := (mem_ter2_11_iff _).mpr rfl
  have hmem : LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) e.symm ![1, 1] ∈ ter2_10 :=
    he ▸ Submodule.mem_map_of_mem h11
  rw [mem_ter2_10_iff] at hmem
  have hval : (![1, 1] : Fin 2 → ZMod 3) (e.symm 1) = 1 := by
    generalize e.symm 1 = j; revert j; decide
  exact (by decide : (1 : ZMod 3) ≠ 0) (hval.symm.trans hmem)

/-- `ter2_10` and `ter2_12` are not permutation equivalent. -/
theorem not_isPermutationEquivalent_ter2_10_ter2_12 :
    ¬ TauCeti.IsPermutationEquivalent ter2_10 ter2_12 := by
  intro h
  obtain ⟨e, he⟩ := TauCeti.isPermutationEquivalent_iff.mp h
  have h10 : (![1, 0] : Fin 2 → ZMod 3) ∈ ter2_10 := (mem_ter2_10_iff _).mpr rfl
  have hmem : LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) e.symm ![1, 0] ∈ ter2_12 :=
    he ▸ Submodule.mem_map_of_mem h10
  rw [mem_ter2_12_iff] at hmem
  have hsum : ∑ i : Fin 2, (![1, 0] : Fin 2 → ZMod 3) (e.symm i) = 0 := by
    simpa [Fin.sum_univ_two] using hmem
  rw [e.symm.sum_comp (fun i : Fin 2 ↦ (![1, 0] : Fin 2 → ZMod 3) i)] at hsum
  exact (by decide : ∑ i : Fin 2, (![1, 0] : Fin 2 → ZMod 3) i ≠ 0) hsum

/-- `ter2_11` and `ter2_12` are not permutation equivalent. -/
theorem not_isPermutationEquivalent_ter2_11_ter2_12 :
    ¬ TauCeti.IsPermutationEquivalent ter2_11 ter2_12 := by
  intro h
  obtain ⟨e, he⟩ := TauCeti.isPermutationEquivalent_iff.mp h
  have h11 : (![1, 1] : Fin 2 → ZMod 3) ∈ ter2_11 := (mem_ter2_11_iff _).mpr rfl
  have hmem : LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) e.symm ![1, 1] ∈ ter2_12 :=
    he ▸ Submodule.mem_map_of_mem h11
  rw [mem_ter2_12_iff] at hmem
  have hsum : ∑ i : Fin 2, (![1, 1] : Fin 2 → ZMod 3) (e.symm i) = 0 := by
    simpa [Fin.sum_univ_two] using hmem
  rw [e.symm.sum_comp (fun i : Fin 2 ↦ (![1, 1] : Fin 2 → ZMod 3) i)] at hsum
  exact (by decide : ∑ i : Fin 2, (![1, 1] : Fin 2 → ZMod 3) i ≠ 0) hsum

/-- `ter2_10` is not a cyclic ternary code (the cyclic shift of $(1, 0)$ is $(0, 1) \notin
\mathrm{ter2\_10}$). -/
theorem not_isCyclicCode_ter2_10 : ¬ TauCeti.IsCyclicCode ter2_10 := by
  intro hcyc
  have hshift := (TauCeti.isCyclicCode_iff.mp hcyc) ![1, 0] ((mem_ter2_10_iff _).mpr rfl)
  rw [mem_ter2_10_iff] at hshift
  have h1 : TauCeti.cyclicShift (ZMod 3) 2 ![1, 0] 1 = 1 :=
    TauCeti.cyclicShift_apply_succ ![1, 0] 0
  exact (by decide : (1 : ZMod 3) ≠ 0) (h1.symm.trans hshift)

/-- `ter2_11` is a cyclic ternary code. -/
theorem isCyclicCode_ter2_11 : TauCeti.IsCyclicCode ter2_11 := by
  rw [TauCeti.isCyclicCode_iff]
  intro v hv
  rw [mem_ter2_11_iff] at hv ⊢
  have h0 : TauCeti.cyclicShift (ZMod 3) 2 v 0 = v 1 := TauCeti.cyclicShift_apply_zero v
  have h1 : TauCeti.cyclicShift (ZMod 3) 2 v 1 = v 0 := TauCeti.cyclicShift_apply_succ v 0
  rw [h0, h1, hv]

/-- `ter2_12` is a cyclic ternary code. -/
theorem isCyclicCode_ter2_12 : TauCeti.IsCyclicCode ter2_12 := by
  rw [TauCeti.isCyclicCode_iff]
  intro v hv
  rw [mem_ter2_12_iff] at hv ⊢
  have h0 : TauCeti.cyclicShift (ZMod 3) 2 v 0 = v 1 := TauCeti.cyclicShift_apply_zero v
  have h1 : TauCeti.cyclicShift (ZMod 3) 2 v 1 = v 0 := TauCeti.cyclicShift_apply_succ v 0
  rw [h0, h1, add_comm, hv]

/-! ### Part 3: Ternary self-dual codes of length $n = 4$ -/

/-- Every nonzero codeword of a ternary self-orthogonal code of length $4$ has Hamming weight $3$.
-/
private theorem hammingNorm_eq_three_of_isSelfOrthogonal_ternary_four {C : TernaryCode 4}
    (hC : C.IsSelfOrthogonal) {v : Fin 4 → ZMod 3} (hv : v ∈ C) (hv0 : v ≠ 0) :
    hammingNorm v = 3 := by
  have hdvd : 3 ∣ hammingNorm v := TauCeti.three_dvd_hammingNorm_of_isSelfOrthogonal hC hv
  have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv0
  have hle : hammingNorm v ≤ 4 := hammingNorm_le_fin v
  obtain ⟨k, hk⟩ := hdvd
  omega

/-- Every vector in $\mathbb{F}_3^4$ of Hamming weight $3$ has a unique zero coordinate. -/
private theorem exists_unique_zero_of_hammingNorm_eq_three {v : Fin 4 → ZMod 3}
    (hv : hammingNorm v = 3) : ∃ j : Fin 4, ∀ i : Fin 4, v i = 0 ↔ i = j := by
  have hcompl : (Finset.univ.filter fun i : Fin 4 ↦ v i ≠ 0)ᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, ← hammingNorm_eq_card_filter, hv]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl
  refine ⟨j, fun i ↦ ?_⟩
  simpa only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not,
    Finset.mem_singleton] using Finset.ext_iff.mp hj i

/-- Explicit coordinate permutation mapping each of the $8$ systematic generator pairs
`![1, 0, a, b]`, `![0, 1, c, d]` of a ternary self-dual length-$4$ code into `TauCeti.tetracode`. -/
private def tetraPerm (a b c : ZMod 3) : Equiv.Perm (Fin 4) :=
  if a = 1 then
    if b = 1 then if c = 1 then 1 else Equiv.swap 2 3
    else if c = 1 then Equiv.swap 0 1 else Equiv.swap 0 1 * Equiv.swap 1 2
  else
    if b = 1 then
      if c = 1 then Equiv.swap 0 1 * Equiv.swap 2 3
      else Equiv.swap 2 3 * (Equiv.swap 0 1 * Equiv.swap 1 2)
    else if c = 1 then Equiv.swap 1 2 else Equiv.swap 2 3 * Equiv.swap 1 2

private theorem exists_perm_generators_mem_tetracode (a b c d : ZMod 3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (h : a * c + b * d = 0) :
    ∃ σ : Equiv.Perm (Fin 4),
      (![1, 0, a, b] : Fin 4 → ZMod 3) ∘ σ ∈ TauCeti.tetracode ∧
        (![0, 1, c, d] : Fin 4 → ZMod 3) ∘ σ ∈ TauCeti.tetracode := by
  refine ⟨tetraPerm a b c, ?_⟩
  rw [TauCeti.mem_tetracode_iff, TauCeti.mem_tetracode_iff]
  revert a b c d ha hb hc hd h
  decide

/-- Every ternary self-dual code of length $4$ is permutation equivalent to the tetracode
`TauCeti.tetracode`. -/
theorem isPermutationEquivalent_tetracode_of_isSelfDual (C : TernaryCode 4) (hC : C.IsSelfDual) :
    TauCeti.IsPermutationEquivalent C TauCeti.tetracode := by
  have hdim : Module.finrank (ZMod 3) C = 2 := by
    have h := hC.two_mul_finrank_eq_card; rw [Fintype.card_fin] at h; omega
  have hne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨v₁, hv₁C, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨j₁, hj₁⟩ := exists_unique_zero_of_hammingNorm_eq_three
    (hammingNorm_eq_three_of_isSelfOrthogonal_ternary_four hC.isSelfOrthogonal hv₁C hv₁0)
  let e₁ : Equiv.Perm (Fin 4) := Equiv.swap 1 j₁
  let C₁ : TernaryCode 4 := TauCeti.reindex C e₁
  have hC₁_sd : C₁.IsSelfDual := isSelfDual_reindex hC e₁
  have hC₁_dim : Module.finrank (ZMod 3) C₁ = 2 := by rw [TauCeti.finrank_reindex, hdim]
  let w₁ : Fin 4 → ZMod 3 := v₁ ∘ e₁
  have hw₁_mem : w₁ ∈ C₁ := comp_mem_reindex hv₁C e₁
  have hw₁_1 : w₁ 1 = 0 := by
    change v₁ (Equiv.swap 1 j₁ 1) = 0; rw [Equiv.swap_apply_left]; exact (hj₁ j₁).mpr rfl
  have hw₁_ne : ∀ i : Fin 4, i ≠ 1 → w₁ i ≠ 0 := fun i hi h0 ↦
    hi (e₁.injective (by simpa [e₁] using (hj₁ (e₁ i)).mp h0))
  let u₁ : Fin 4 → ZMod 3 := (w₁ 0)⁻¹ • w₁
  have hu₁_mem : u₁ ∈ C₁ := C₁.smul_mem _ hw₁_mem
  have hu₁_0 : u₁ 0 = 1 := inv_mul_cancel₀ (hw₁_ne 0 (by decide))
  have hu₁_1 : u₁ 1 = 0 := by simp [u₁, hw₁_1]
  have hu₁_2 : u₁ 2 ≠ 0 := mul_ne_zero (inv_ne_zero (hw₁_ne 0 (by decide))) (hw₁_ne 2 (by decide))
  have hu₁_3 : u₁ 3 ≠ 0 := mul_ne_zero (inv_ne_zero (hw₁_ne 0 (by decide))) (hw₁_ne 3 (by decide))
  have hu₁_ne0 : u₁ ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [hu₁_0] at this
  have hnot_le : ¬ C₁ ≤ Submodule.span (ZMod 3) {u₁} := fun hle ↦ by
    have hle_dim := Submodule.finrank_mono hle
    rw [hC₁_dim, finrank_span_singleton hu₁_ne0] at hle_dim; omega
  obtain ⟨v₂, hv₂C₁, hv₂_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  let w₂ : Fin 4 → ZMod 3 := v₂ - v₂ 0 • u₁
  have hw₂_mem : w₂ ∈ C₁ := C₁.sub_mem hv₂C₁ (C₁.smul_mem _ hu₁_mem)
  have hw₂_ne0 : w₂ ≠ 0 := fun h0 ↦ hv₂_not <|
    (sub_eq_zero.mp h0) ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hw₂_0 : w₂ 0 = 0 := by simp [w₂, hu₁_0]
  obtain ⟨j₂, hj₂⟩ := exists_unique_zero_of_hammingNorm_eq_three
    (hammingNorm_eq_three_of_isSelfOrthogonal_ternary_four hC₁_sd.isSelfOrthogonal hw₂_mem hw₂_ne0)
  have hw₂_ne : ∀ i : Fin 4, i ≠ 0 → w₂ i ≠ 0 := fun i hi h0 ↦
    hi (((hj₂ 0).mp hw₂_0).symm ▸ (hj₂ i).mp h0)
  let u₂ : Fin 4 → ZMod 3 := (w₂ 1)⁻¹ • w₂
  have hu₂_mem : u₂ ∈ C₁ := C₁.smul_mem _ hw₂_mem
  have hu₂_0 : u₂ 0 = 0 := by simp [u₂, hw₂_0]
  have hu₂_1 : u₂ 1 = 1 := inv_mul_cancel₀ (hw₂_ne 1 (by decide))
  have hu₂_2 : u₂ 2 ≠ 0 := mul_ne_zero (inv_ne_zero (hw₂_ne 1 (by decide))) (hw₂_ne 2 (by decide))
  have hu₂_3 : u₂ 3 ≠ 0 := mul_ne_zero (inv_ne_zero (hw₂_ne 1 (by decide))) (hw₂_ne 3 (by decide))
  have hu₁_vec : u₁ = ![1, 0, u₁ 2, u₁ 3] := by ext i; fin_cases i <;> simp [hu₁_0, hu₁_1]
  have hu₂_vec : u₂ = ![0, 1, u₂ 2, u₂ 3] := by ext i; fin_cases i <;> simp [hu₂_0, hu₂_1]
  have horth : u₁ 2 * u₂ 2 + u₁ 3 * u₂ 3 = 0 := by
    have hdot := Submodule.isSelfOrthogonal_iff.mp hC₁_sd.isSelfOrthogonal u₁ hu₁_mem u₂ hu₂_mem
    simp only [dotProduct, Fin.sum_univ_four, hu₁_0, hu₁_1, hu₂_0, hu₂_1,
      mul_zero, zero_mul, add_zero, zero_add] at hdot
    exact hdot
  have hspan_eq : Submodule.span (ZMod 3) {u₁, u₂} = C₁ := by
    have hle : Submodule.span (ZMod 3) {u₁, u₂} ≤ C₁ := by
      rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
    have hli : LinearIndependent (ZMod 3) ![u₁, u₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hg0 := congrFun hg 0
      have hg1 := congrFun hg 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hu₁_0, hu₁_1, hu₂_0, hu₂_1, mul_one, mul_zero, add_zero,
        zero_add, Pi.zero_apply] at hg0 hg1
      fin_cases i
      · exact hg0
      · exact hg1
    have hrange : Set.range ![u₁, u₂] = {u₁, u₂} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
    have hdim_span : Module.finrank (ZMod 3) (Submodule.span (ZMod 3) {u₁, u₂}) = 2 := by
      rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_span, hC₁_dim])
  obtain ⟨σ, hσ₁, hσ₂⟩ :=
    exists_perm_generators_mem_tetracode (u₁ 2) (u₁ 3) (u₂ 2) (u₂ 3) hu₁_2 hu₁_3 hu₂_2 hu₂_3 horth
  have hle_tetra : TauCeti.reindex C₁ σ ≤ TauCeti.tetracode := by
    rw [← hspan_eq]
    refine reindex_span_le ?_
    rintro x (rfl | rfl)
    · exact hu₁_vec.symm ▸ hσ₁
    · exact hu₂_vec.symm ▸ hσ₂
  have heq_tetra : TauCeti.reindex C₁ σ = TauCeti.tetracode :=
    Submodule.eq_of_le_of_finrank_eq hle_tetra
      (by rw [TauCeti.finrank_reindex, hC₁_dim, TauCeti.finrank_tetracode])
  exact isPermutationEquivalent_of_reindex_eq
    ((TauCeti.reindex_reindex C e₁ σ).symm.trans heq_tetra)

/-- No vector of Hamming weight $3$ in $\mathbb{F}_3^4$ is orthogonal to its double cyclic shift.
-/
private theorem dotProduct_cyclicShift_two_ne_zero_of_hammingNorm_eq_three
    {v : Fin 4 → ZMod 3} (hv : hammingNorm v = 3) :
    v ⬝ᵥ TauCeti.cyclicShift (ZMod 3) 4 (TauCeti.cyclicShift (ZMod 3) 4 v) ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_unique_zero_of_hammingNorm_eq_three hv
  have hshift (u : Fin 4 → ZMod 3) :
      TauCeti.cyclicShift (ZMod 3) 4 u 0 = u 3 ∧
      TauCeti.cyclicShift (ZMod 3) 4 u 1 = u 0 ∧
      TauCeti.cyclicShift (ZMod 3) 4 u 2 = u 1 ∧
      TauCeti.cyclicShift (ZMod 3) 4 u 3 = u 2 :=
    ⟨TauCeti.cyclicShift_apply_zero u,
     TauCeti.cyclicShift_apply_succ u 0,
     TauCeti.cyclicShift_apply_succ u 1,
     TauCeti.cyclicShift_apply_succ u 2⟩
  have h0 : TauCeti.cyclicShift (ZMod 3) 4 (TauCeti.cyclicShift (ZMod 3) 4 v) 0 = v 2 :=
    (hshift _).1.trans (hshift v).2.2.2
  have h1 : TauCeti.cyclicShift (ZMod 3) 4 (TauCeti.cyclicShift (ZMod 3) 4 v) 1 = v 3 :=
    (hshift _).2.1.trans (hshift v).1
  have h2 : TauCeti.cyclicShift (ZMod 3) 4 (TauCeti.cyclicShift (ZMod 3) 4 v) 2 = v 0 :=
    (hshift _).2.2.1.trans (hshift v).2.1
  have h3 : TauCeti.cyclicShift (ZMod 3) 4 (TauCeti.cyclicShift (ZMod 3) 4 v) 3 = v 1 :=
    (hshift _).2.2.2.trans (hshift v).2.2.1
  have hdot :
      v ⬝ᵥ TauCeti.cyclicShift (ZMod 3) 4 (TauCeti.cyclicShift (ZMod 3) 4 v) =
        2 * (v 0 * v 2 + v 1 * v 3) := by
    simp only [dotProduct, Fin.sum_univ_four, h0, h1, h2, h3]; ring
  rw [hdot]
  have h2_ne : (2 : ZMod 3) ≠ 0 := by decide
  have hne_j : ∀ i : Fin 4, i ≠ j → v i ≠ 0 := fun i hi h0 ↦ hi ((hj i).mp h0)
  fin_cases j
  · rw [(hj 0).mpr rfl, zero_mul, zero_add]
    exact mul_ne_zero h2_ne (mul_ne_zero (hne_j 1 (by decide)) (hne_j 3 (by decide)))
  · rw [(hj 1).mpr rfl, zero_mul, add_zero]
    exact mul_ne_zero h2_ne (mul_ne_zero (hne_j 0 (by decide)) (hne_j 2 (by decide)))
  · rw [(hj 2).mpr rfl, mul_zero, zero_add]
    exact mul_ne_zero h2_ne (mul_ne_zero (hne_j 1 (by decide)) (hne_j 3 (by decide)))
  · rw [(hj 3).mpr rfl, mul_zero, add_zero]
    exact mul_ne_zero h2_ne (mul_ne_zero (hne_j 0 (by decide)) (hne_j 2 (by decide)))

/-- No nonzero ternary self-orthogonal code of length $4$ is cyclic. -/
theorem not_isCyclicCode_of_isSelfOrthogonal_ternary_four (C : TernaryCode 4)
    (hC : C.IsSelfOrthogonal) (hne : C ≠ ⊥) : ¬ TauCeti.IsCyclicCode C := by
  intro hcyc
  obtain ⟨v, hvC, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv_wt : hammingNorm v = 3 :=
    hammingNorm_eq_three_of_isSelfOrthogonal_ternary_four hC hvC hv0
  have hv1 : TauCeti.cyclicShift (ZMod 3) 4 v ∈ C := TauCeti.isCyclicCode_iff.mp hcyc v hvC
  have hv2 : TauCeti.cyclicShift (ZMod 3) 4 (TauCeti.cyclicShift (ZMod 3) 4 v) ∈ C :=
    TauCeti.isCyclicCode_iff.mp hcyc _ hv1
  exact dotProduct_cyclicShift_two_ne_zero_of_hammingNorm_eq_three hv_wt
    (Submodule.isSelfOrthogonal_iff.mp hC v hvC _ hv2)

/-- No ternary self-dual code of length $4$ is cyclic. -/
theorem not_isCyclicCode_of_isSelfDual_ternary_four (C : TernaryCode 4) (hC : C.IsSelfDual) :
    ¬ TauCeti.IsCyclicCode C := by
  refine not_isCyclicCode_of_isSelfOrthogonal_ternary_four C hC.isSelfOrthogonal ?_
  intro hbot
  have hdim := hC.two_mul_finrank_eq_card
  rw [hbot, finrank_bot, Fintype.card_fin] at hdim
  omega

/-- In particular, the tetracode `TauCeti.tetracode` is not cyclic. -/
theorem not_isCyclicCode_tetracode : ¬ TauCeti.IsCyclicCode TauCeti.tetracode :=
  not_isCyclicCode_of_isSelfDual_ternary_four TauCeti.tetracode TauCeti.isSelfDual_tetracode

end Papers.arxiv_2502_18069
