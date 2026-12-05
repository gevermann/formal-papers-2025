module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamoru Shibata, "Advance sharing for
   stabilizer-based quantum secret sharing schemes", arXiv:2502.06247 (v1),
   https://arxiv.org/abs/2502.06247v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06247.PauliStabilizer
public import TauCeti.InformationTheory.Coding.Puncture.Basic

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Duality

/-!
# Symplectic Shortening, Duality, and Restricted Stabilizers

This module formalizes shortening $C_{(s)}^{(J)}$ and puncturing of symplectic codes
$C \le \mathbb{F}_p^{2n}$, bridging them to `TauCeti.shorten` and `TauCeti.puncture`, and
proves symplectic shortening–puncturing duality, rank-nullity identities, the restricted
stabilizers $S_{(s)}^{(J)}$ and $S_{(s)}^{(\overline{J})}$, and the key dimension identity
$\dim f(S)_{(s)}^{(\overline{J})} + \ell + k = |J|$ ensuring $\ell + k \le |J|$ whenever
$J$ is qualified.

## Main declarations

- `Papers.arxiv_2502_06247.symplecticShorten`, `Papers.arxiv_2502_06247.symplecticPuncture`:
  shortening (selecting vectors vanishing on $J$ and deleting $J$, leaving $J^c$) and puncturing
  (projecting onto $J^c$), defined via `TauCeti.shorten` and `TauCeti.puncture`.
- `Papers.arxiv_2502_06247.symplecticShorten_symplecticDual`,
  `Papers.arxiv_2502_06247.symplecticPuncture_symplecticDual`: symplectic duality between
  shortening and puncturing.
- `Papers.arxiv_2502_06247.finrank_symplecticShorten_add_finrank_symplecticPuncture_compl`,
  `Papers.arxiv_2502_06247.finrank_symplecticShorten_add_two_card`: exact rank-nullity and
  EAQECC dimension identity for Eq. (4).
- `Papers.arxiv_2502_06247.IsQualifiedSymplectic`,
  `Papers.arxiv_2502_06247.shortenedStabilizer`,
  `Papers.arxiv_2502_06247.restrictedStabilizer`,
  `Papers.arxiv_2502_06247.finrank_symplecticShorten_compl_add_ell_add_k`: restricted
  stabilizers $S_{(s)}^{(J)}$ and $S_{(s)}^{(\overline{J})}$, compatible characters, codespace
  dimensions, and $\dim f(S)_{(s)}^{(\overline{J})} + \ell + k = |J|$.

## Source correspondence

- `arXiv.tex` (`arXiv:2502.06247v1`), Sections 2.2–2.3 and 4
  (`arXiv.tex:144-196, 264-265`):
  - Shortening $C_{(s)}^{(J)}$ (`arXiv.tex:146-148`): `symplecticShorten`.
  - Qualified-set condition $f(S)_{(s)}^{(J)} = (f(S)^\perp)_{(s)}^{(J)}$ (`arXiv.tex:150-152`):
    `IsQualifiedSymplectic`.
  - Shortened stabilizer $S_{(s)}^{(J)} = f^{-1}(f(S)_{(s)}^{(J)})$ and codespace dimension
    $\dim Q(S_{(s)}^{(J)}) = p^\ell$ (`arXiv.tex:178-184`): `shortenedStabilizer`,
    `finrank_stabilizerCodespace_shortened`.
  - Non-negativity $|J| - k - \ell \ge 0$ (`arXiv.tex:264`): `ell_add_k_le_card`.

## Formalization Notes

- At `arXiv.tex:183`, the paper writes $\ell = \dim Q(S_{(s)}^{(J)})$ instead of
  $\dim Q(S_{(s)}^{(J)}) = p^\ell$ (i.e. $\ell = |\overline{J}| - \dim f(S)_{(s)}^{(J)}$);
  `finrank_stabilizerCodespace_shortened` establishes the corrected exponential identity
  `p ^ (Jᶜ.card - finrank (symplecticShorten (stabilizerCode hω S) J))` matching
  `arXiv.tex:184, 193, 258, 282, 339-343` (explicitly refuted and repaired in `ExampleOne.lean`).
-/

public section

namespace Papers.arxiv_2502_06247

open Complex Matrix
open scoped BigOperators

section SymplecticOperations

variable (F ι : Type*) [Semiring F]

/-- Linear equivalence flattening phase space `(ι → F) × (ι → F)` into `ι ⊕ ι → F`. -/
def symplecticProdEquivSum : ((ι → F) × (ι → F)) ≃ₗ[F] (ι ⊕ ι → F) where
  toFun u := Sum.elim u.1 u.2
  invFun v := (fun i ↦ v (.inl i), fun i ↦ v (.inr i))
  left_inv u := Prod.ext rfl rfl
  right_inv v := funext fun x ↦ by cases x <;> rfl
  map_add' u v := funext fun x ↦ by cases x <;> rfl
  map_smul' c u := funext fun x ↦ by cases x <;> rfl

variable {F ι}

@[simp]
theorem symplecticProdEquivSum_apply_inl (u : (ι → F) × (ι → F)) (i : ι) :
    symplecticProdEquivSum F ι u (.inl i) = u.1 i := by rfl

@[simp]
theorem symplecticProdEquivSum_apply_inr (u : (ι → F) × (ι → F)) (i : ι) :
    symplecticProdEquivSum F ι u (.inr i) = u.2 i := by rfl

@[simp]
theorem symplecticProdEquivSum_symm_apply (v : ι ⊕ ι → F) :
    (symplecticProdEquivSum F ι).symm v = (fun i ↦ v (.inl i), fun i ↦ v (.inr i)) := by rfl

/-- The coordinate set in `ι ⊕ ι` retained when deleting `J : Finset ι`. -/
def symplecticKeepSet (J : Finset ι) : Set (ι ⊕ ι) :=
  {x | x.elim (· ∉ J) (· ∉ J)}

@[simp]
theorem mem_symplecticKeepSet_inl {J : Finset ι} {i : ι} :
    Sum.inl i ∈ symplecticKeepSet J ↔ i ∉ J := Iff.rfl

@[simp]
theorem mem_symplecticKeepSet_inr {J : Finset ι} {i : ι} :
    Sum.inr i ∈ symplecticKeepSet J ↔ i ∉ J := Iff.rfl

theorem compl_symplecticKeepSet [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    (symplecticKeepSet J)ᶜ = symplecticKeepSet Jᶜ := by
  ext x
  cases x <;> simp [symplecticKeepSet]

/-- Equivalence identifying `↥Jᶜ ⊕ ↥Jᶜ` with `↥(symplecticKeepSet J)`. -/
def symplecticKeepEquiv [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    ↥Jᶜ ⊕ ↥Jᶜ ≃ ↥(symplecticKeepSet J) where
  toFun x := match x with
    | .inl i => ⟨.inl i.1, mem_symplecticKeepSet_inl.mpr (Finset.mem_compl.mp i.2)⟩
    | .inr i => ⟨.inr i.1, mem_symplecticKeepSet_inr.mpr (Finset.mem_compl.mp i.2)⟩
  invFun x := match x with
    | ⟨.inl i, hi⟩ => .inl ⟨i, Finset.mem_compl.mpr (mem_symplecticKeepSet_inl.mp hi)⟩
    | ⟨.inr i, hi⟩ => .inr ⟨i, Finset.mem_compl.mpr (mem_symplecticKeepSet_inr.mp hi)⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨x, hx⟩; cases x <;> rfl

variable (F) in
/-- Linear equivalence identifying `((↥Jᶜ → F) × (↥Jᶜ → F))` with `↥(symplecticKeepSet J) → F`. -/
def symplecticKeepLinearEquiv [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    ((↥Jᶜ → F) × (↥Jᶜ → F)) ≃ₗ[F] (↥(symplecticKeepSet J) → F) :=
  (symplecticProdEquivSum F ↥Jᶜ).trans
    (LinearEquiv.funCongrLeft F F (symplecticKeepEquiv J).symm)

@[simp]
theorem symplecticKeepLinearEquiv_apply_inl [Fintype ι] [DecidableEq ι] {J : Finset ι}
    (y : (↥Jᶜ → F) × (↥Jᶜ → F)) (i : ι) (hi : Sum.inl i ∈ symplecticKeepSet J) :
    symplecticKeepLinearEquiv F J y ⟨.inl i, hi⟩ =
      y.1 ⟨i, Finset.mem_compl.mpr (mem_symplecticKeepSet_inl.mp hi)⟩ := by
  rfl

@[simp]
theorem symplecticKeepLinearEquiv_apply_inr [Fintype ι] [DecidableEq ι] {J : Finset ι}
    (y : (↥Jᶜ → F) × (↥Jᶜ → F)) (i : ι) (hi : Sum.inr i ∈ symplecticKeepSet J) :
    symplecticKeepLinearEquiv F J y ⟨.inr i, hi⟩ =
      y.2 ⟨i, Finset.mem_compl.mpr (mem_symplecticKeepSet_inr.mp hi)⟩ := by
  rfl

end SymplecticOperations

section ShortenPunctureField

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- Shortening `C_{(s)}^{(J)}`: selects vectors in `C` vanishing on `J` and restricts to `↥Jᶜ`. -/
noncomputable def symplecticShorten (C : Submodule F ((ι → F) × (ι → F))) (J : Finset ι) :
    Submodule F ((↥Jᶜ → F) × (↥Jᶜ → F)) :=
  (TauCeti.shorten (C.map (symplecticProdEquivSum F ι : _ →ₗ[F] _))
    (symplecticKeepSet J)).comap (symplecticKeepLinearEquiv F J : _ →ₗ[F] _)

/-- Puncturing `C_{(p)}^{(J)}`: restricts vectors in `C` to `↥Jᶜ`. -/
noncomputable def symplecticPuncture (C : Submodule F ((ι → F) × (ι → F))) (J : Finset ι) :
    Submodule F ((↥Jᶜ → F) × (↥Jᶜ → F)) :=
  (TauCeti.puncture (C.map (symplecticProdEquivSum F ι : _ →ₗ[F] _))
    (symplecticKeepSet J)).comap (symplecticKeepLinearEquiv F J : _ →ₗ[F] _)

/-- Definitional expansion of `symplecticShorten`. -/
theorem symplecticShorten_def (C : Submodule F ((ι → F) × (ι → F))) (J : Finset ι) :
    symplecticShorten C J =
      (TauCeti.shorten (C.map (symplecticProdEquivSum F ι : _ →ₗ[F] _))
        (symplecticKeepSet J)).comap (symplecticKeepLinearEquiv F J : _ →ₗ[F] _) := by
  rfl

/-- Definitional expansion of `symplecticPuncture`. -/
theorem symplecticPuncture_def (C : Submodule F ((ι → F) × (ι → F))) (J : Finset ι) :
    symplecticPuncture C J =
      (TauCeti.puncture (C.map (symplecticProdEquivSum F ι : _ →ₗ[F] _))
        (symplecticKeepSet J)).comap (symplecticKeepLinearEquiv F J : _ →ₗ[F] _) := by
  rfl

/-- Membership in `symplecticShorten C J`. -/
@[simp, grind =]
theorem mem_symplecticShorten {C : Submodule F ((ι → F) × (ι → F))} {J : Finset ι}
    {y : (↥Jᶜ → F) × (↥Jᶜ → F)} :
    y ∈ symplecticShorten C J ↔
      ∃ x ∈ C, (∀ j ∈ J, x.1 j = 0 ∧ x.2 j = 0) ∧
        ∀ j : ↥Jᶜ, x.1 j.1 = y.1 j ∧ x.2 j.1 = y.2 j := by
  simp only [symplecticShorten_def, Submodule.mem_comap, LinearEquiv.coe_coe,
    TauCeti.mem_shorten, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hzero, hkeep⟩
    refine ⟨x, hx, fun j hj ↦ ?_, fun j ↦ ?_⟩
    · exact ⟨hzero (.inl j) (by simp [hj]), hzero (.inr j) (by simp [hj])⟩
    · exact ⟨hkeep ⟨.inl j.1, mem_symplecticKeepSet_inl.mpr (Finset.mem_compl.mp j.2)⟩,
        hkeep ⟨.inr j.1, mem_symplecticKeepSet_inr.mpr (Finset.mem_compl.mp j.2)⟩⟩
  · rintro ⟨x, hx, hzero, hkeep⟩
    refine ⟨symplecticProdEquivSum F ι x, ⟨x, hx, rfl⟩, ?_, ?_⟩
    · rintro (j | j) hj
      · exact (hzero j (by simpa using hj)).1
      · exact (hzero j (by simpa using hj)).2
    · rintro ⟨(j | j), hj⟩
      · exact (hkeep ⟨j, Finset.mem_compl.mpr (mem_symplecticKeepSet_inl.mp hj)⟩).1
      · exact (hkeep ⟨j, Finset.mem_compl.mpr (mem_symplecticKeepSet_inr.mp hj)⟩).2

/-- Membership in `symplecticPuncture C J`. -/
@[simp, grind =]
theorem mem_symplecticPuncture {C : Submodule F ((ι → F) × (ι → F))} {J : Finset ι}
    {y : (↥Jᶜ → F) × (↥Jᶜ → F)} :
    y ∈ symplecticPuncture C J ↔
      ∃ x ∈ C, ∀ j : ↥Jᶜ, x.1 j.1 = y.1 j ∧ x.2 j.1 = y.2 j := by
  simp only [symplecticPuncture_def, Submodule.mem_comap, LinearEquiv.coe_coe,
    TauCeti.mem_puncture, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hkeep⟩
    exact ⟨x, hx, fun j ↦
      ⟨hkeep ⟨.inl j.1, mem_symplecticKeepSet_inl.mpr (Finset.mem_compl.mp j.2)⟩,
       hkeep ⟨.inr j.1, mem_symplecticKeepSet_inr.mpr (Finset.mem_compl.mp j.2)⟩⟩⟩
  · rintro ⟨x, hx, hkeep⟩
    refine ⟨symplecticProdEquivSum F ι x, ⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨(j | j), hj⟩
    · exact (hkeep ⟨j, Finset.mem_compl.mpr (mem_symplecticKeepSet_inl.mp hj)⟩).1
    · exact (hkeep ⟨j, Finset.mem_compl.mpr (mem_symplecticKeepSet_inr.mp hj)⟩).2

/-- Zero-extension of a vector on `↥Jᶜ` to all of `ι`. -/
def symplecticExtend (J : Finset ι) (y : (↥Jᶜ → F) × (↥Jᶜ → F)) : (ι → F) × (ι → F) :=
  (fun i ↦ if hi : i ∈ Jᶜ then y.1 ⟨i, hi⟩ else 0,
   fun i ↦ if hi : i ∈ Jᶜ then y.2 ⟨i, hi⟩ else 0)

@[simp]
theorem symplecticExtend_fst_coe (J : Finset ι) (y : (↥Jᶜ → F) × (↥Jᶜ → F)) (j : ↥Jᶜ) :
    (symplecticExtend J y).1 j.1 = y.1 j := by
  simp only [symplecticExtend, j.2, ↓reduceDIte]

@[simp]
theorem symplecticExtend_snd_coe (J : Finset ι) (y : (↥Jᶜ → F) × (↥Jᶜ → F)) (j : ↥Jᶜ) :
    (symplecticExtend J y).2 j.1 = y.2 j := by
  simp only [symplecticExtend, j.2, ↓reduceDIte]

@[simp]
theorem symplecticExtend_fst_of_mem (J : Finset ι) (y : (↥Jᶜ → F) × (↥Jᶜ → F))
    {j : ι} (hj : j ∈ J) : (symplecticExtend J y).1 j = 0 := by
  simp [symplecticExtend, hj]

@[simp]
theorem symplecticExtend_snd_of_mem (J : Finset ι) (y : (↥Jᶜ → F) × (↥Jᶜ → F))
    {j : ι} (hj : j ∈ J) : (symplecticExtend J y).2 j = 0 := by
  simp [symplecticExtend, hj]

/-- `y ∈ symplecticShorten C J` iff its zero-extension belongs to `C`. -/
theorem mem_symplecticShorten_iff_extend {C : Submodule F ((ι → F) × (ι → F))} {J : Finset ι}
    {y : (↥Jᶜ → F) × (↥Jᶜ → F)} :
    y ∈ symplecticShorten C J ↔ symplecticExtend J y ∈ C := by
  rw [mem_symplecticShorten]
  constructor
  · rintro ⟨x, hx, hzero, hkeep⟩
    have heq : symplecticExtend J y = x := by
      ext i
      · by_cases hi : i ∈ J
        · rw [symplecticExtend_fst_of_mem J y hi, (hzero i hi).1]
        · have hic : i ∈ Jᶜ := Finset.mem_compl.mpr hi
          change (symplecticExtend J y).1 (Subtype.val ⟨i, hic⟩) = x.1 i
          rw [symplecticExtend_fst_coe, (hkeep ⟨i, hic⟩).1]
      · by_cases hi : i ∈ J
        · rw [symplecticExtend_snd_of_mem J y hi, (hzero i hi).2]
        · have hic : i ∈ Jᶜ := Finset.mem_compl.mpr hi
          change (symplecticExtend J y).2 (Subtype.val ⟨i, hic⟩) = x.2 i
          rw [symplecticExtend_snd_coe, (hkeep ⟨i, hic⟩).2]
    exact heq ▸ hx
  · intro hmem
    refine ⟨symplecticExtend J y, hmem, fun j hj ↦ ?_, fun j ↦ ?_⟩
    · exact ⟨symplecticExtend_fst_of_mem J y hj, symplecticExtend_snd_of_mem J y hj⟩
    · exact ⟨symplecticExtend_fst_coe J y j, symplecticExtend_snd_coe J y j⟩

theorem symplecticShorten_mono {C D : Submodule F ((ι → F) × (ι → F))} (h : C ≤ D)
    (J : Finset ι) :
    symplecticShorten C J ≤ symplecticShorten D J :=
  fun _ hy ↦ mem_symplecticShorten_iff_extend.mpr (h (mem_symplecticShorten_iff_extend.mp hy))

theorem symplecticShorten_le_symplecticPuncture (C : Submodule F ((ι → F) × (ι → F)))
    (J : Finset ι) :
    symplecticShorten C J ≤ symplecticPuncture C J := by
  intro y hy
  rw [mem_symplecticShorten] at hy
  rw [mem_symplecticPuncture]
  rcases hy with ⟨x, hx, _, hkeep⟩
  exact ⟨x, hx, hkeep⟩

theorem symplecticForm_symplecticExtend_eq {J : Finset ι} (u : (ι → F) × (ι → F))
    (y : (↥Jᶜ → F) × (↥Jᶜ → F)) :
    TauCeti.symplecticForm u (symplecticExtend J y) =
      TauCeti.symplecticForm (fun j : ↥Jᶜ ↦ u.1 j.1, fun j : ↥Jᶜ ↦ u.2 j.1) y := by
  simp only [TauCeti.symplecticForm_apply, dotProduct]
  have hdot1 : ∑ i : ι, u.1 i * (symplecticExtend J y).2 i =
      ∑ j : ↥Jᶜ, u.1 j.1 * y.2 j := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ Jᶜ)
      (fun i ↦ u.1 i * (symplecticExtend J y).2 i)]
    have h2 : ∑ j : {i : ι // i ∉ Jᶜ}, u.1 j.1 * (symplecticExtend J y).2 j.1 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj : j.1 ∈ J := by simpa using j.2
        simp [hj]
    rw [h2, add_zero]
    rw [Subsingleton.elim (Subtype.fintype fun i ↦ i ∈ Jᶜ) (Finset.Subtype.fintype Jᶜ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hdot2 : ∑ i : ι, u.2 i * (symplecticExtend J y).1 i =
      ∑ j : ↥Jᶜ, u.2 j.1 * y.1 j := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ Jᶜ)
      (fun i ↦ u.2 i * (symplecticExtend J y).1 i)]
    have h2 : ∑ j : {i : ι // i ∉ Jᶜ}, u.2 j.1 * (symplecticExtend J y).1 j.1 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj : j.1 ∈ J := by simpa using j.2
        simp [hj]
    rw [h2, add_zero]
    rw [Subsingleton.elim (Subtype.fintype fun i ↦ i ∈ Jᶜ) (Finset.Subtype.fintype Jᶜ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [hdot1, hdot2]

/-- Symplectic duality turns puncturing into shortening: `(C^⊥)_{(s)}^{(J)} = (C_{(p)}^{(J)})^⊥`. -/
@[simp]
theorem symplecticShorten_symplecticDual (C : Submodule F ((ι → F) × (ι → F))) (J : Finset ι) :
    symplecticShorten (TauCeti.symplecticDual C) J =
      TauCeti.symplecticDual (symplecticPuncture C J) := by
  ext y
  rw [mem_symplecticShorten_iff_extend, TauCeti.mem_symplecticDual, TauCeti.mem_symplecticDual]
  constructor
  · rintro h w hw
    rw [mem_symplecticPuncture] at hw
    rcases hw with ⟨u, hu, huw⟩
    have h0 := h u hu
    rw [symplecticForm_symplecticExtend_eq] at h0
    have hwu : (fun j : ↥Jᶜ ↦ u.1 j.1, fun j : ↥Jᶜ ↦ u.2 j.1) = w :=
      Prod.ext (funext fun j ↦ (huw j).1) (funext fun j ↦ (huw j).2)
    rwa [← hwu]
  · intro h u hu
    rw [symplecticForm_symplecticExtend_eq]
    exact h _ (mem_symplecticPuncture.mpr ⟨u, hu, fun _ ↦ ⟨rfl, rfl⟩⟩)

/-- Symplectic duality turns shortening into puncturing: `(C^⊥)_{(p)}^{(J)} = (C_{(s)}^{(J)})^⊥`. -/
@[simp]
theorem symplecticPuncture_symplecticDual (C : Submodule F ((ι → F) × (ι → F))) (J : Finset ι) :
    symplecticPuncture (TauCeti.symplecticDual C) J =
      TauCeti.symplecticDual (symplecticShorten C J) := by
  rw [← TauCeti.symplecticDual_symplecticDual (symplecticPuncture (TauCeti.symplecticDual C) J),
    ← symplecticShorten_symplecticDual, TauCeti.symplecticDual_symplecticDual]

theorem finrank_symplecticShorten_eq (C : Submodule F ((ι → F) × (ι → F))) (J : Finset ι) :
    Module.finrank F (symplecticShorten C J) =
      Module.finrank F
        (TauCeti.shorten (C.map (symplecticProdEquivSum F ι : _ →ₗ[F] _))
          (symplecticKeepSet J)) := by
  rw [symplecticShorten_def, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

theorem finrank_symplecticPuncture_eq (C : Submodule F ((ι → F) × (ι → F))) (J : Finset ι) :
    Module.finrank F (symplecticPuncture C J) =
      Module.finrank F
        (TauCeti.puncture (C.map (symplecticProdEquivSum F ι : _ →ₗ[F] _))
          (symplecticKeepSet J)) := by
  rw [symplecticPuncture_def, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

/-- Rank-nullity between `symplecticShorten C J` and `symplecticPuncture C Jᶜ`. -/
theorem finrank_symplecticShorten_add_finrank_symplecticPuncture_compl
    (C : Submodule F ((ι → F) × (ι → F))) (J : Finset ι) :
    Module.finrank F (symplecticShorten C J) + Module.finrank F (symplecticPuncture C Jᶜ) =
      Module.finrank F C := by
  rw [finrank_symplecticShorten_eq, finrank_symplecticPuncture_eq, ← compl_symplecticKeepSet J]
  have hsum := TauCeti.finrank_shorten_add_finrank_puncture_compl
    (C.map (symplecticProdEquivSum F ι : _ →ₗ[F] _)) (symplecticKeepSet J)
  rwa [LinearEquiv.finrank_map_eq] at hsum

private lemma finrank_add_finrank_symplecticDual {κ : Type*} [Fintype κ]
    (D : Submodule F ((κ → F) × (κ → F))) :
    Module.finrank F D + Module.finrank F (TauCeti.symplecticDual D) = 2 * Fintype.card κ := by
  have hdual_eq : TauCeti.symplecticDual D = TauCeti.symplecticForm.orthogonal D := by
    ext v
    rw [TauCeti.mem_symplecticDual, LinearMap.BilinForm.mem_orthogonal_iff]
  have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal
    (TauCeti.isRefl_symplecticForm (F := F) (ι := κ)) D
  have hbot : D ⊓ TauCeti.symplecticForm.orthogonal ⊤ = ⊥ := by
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot TauCeti.nondegenerate_symplecticForm,
      inf_bot_eq]
  have htot : Module.finrank F ((κ → F) × (κ → F)) = 2 * Fintype.card κ := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, two_mul]
  rw [hbot, finrank_bot, add_zero, htot, ← hdual_eq] at hsum
  exact hsum

/-- Master dimension identity behind Eq. (4) (`junbi`, `arXiv.tex:166`):
`dim C_{(s)}^{(J)} + 2 |J| = dim C + dim (C^⊥)_{(s)}^{(Jᶜ)}`. -/
theorem finrank_symplecticShorten_add_two_card
    (C : Submodule F ((ι → F) × (ι → F))) (J : Finset ι) :
    Module.finrank F (symplecticShorten C J) + 2 * J.card =
      Module.finrank F C + Module.finrank F (symplecticShorten (TauCeti.symplecticDual C) Jᶜ) := by
  have hrn := finrank_symplecticShorten_add_finrank_symplecticPuncture_compl C J
  have hdual := finrank_add_finrank_symplecticDual (symplecticPuncture C Jᶜ)
  rw [← symplecticShorten_symplecticDual] at hdual
  have hcc : Fintype.card ↥Jᶜᶜ = J.card := by
    rw [Fintype.card_coe]
    simp
  rw [hcc] at hdual
  omega

/-- Exact Eq. (4) characterization (`arXiv.tex:166`): `dim C_{(s)}^{(J)} + 2|J| = dim C` iff
`(C^⊥)_{(s)}^{(Jᶜ)} = ⊥`. -/
theorem finrank_symplecticShorten_add_two_card_eq_iff
    (C : Submodule F ((ι → F) × (ι → F))) (J : Finset ι) :
    Module.finrank F (symplecticShorten C J) + 2 * J.card = Module.finrank F C ↔
      symplecticShorten (TauCeti.symplecticDual C) Jᶜ = ⊥ := by
  rw [finrank_symplecticShorten_add_two_card]
  constructor
  · intro h
    have h0 : Module.finrank F (symplecticShorten (TauCeti.symplecticDual C) Jᶜ) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
  · intro hbot
    rw [hbot, finrank_bot, add_zero]

/-- Symplectic qualified-set condition `C_{(s)}^{(J)} = (C^⊥)_{(s)}^{(J)}` (`arXiv.tex:151`). -/
def IsQualifiedSymplectic (C : Submodule F ((ι → F) × (ι → F))) (J : Finset ι) : Prop :=
  symplecticShorten C J = symplecticShorten (TauCeti.symplecticDual C) J

/-- Definitional expansion of `IsQualifiedSymplectic`. -/
theorem isQualifiedSymplectic_def (C : Submodule F ((ι → F) × (ι → F))) (J : Finset ι) :
    IsQualifiedSymplectic C J ↔
      symplecticShorten C J = symplecticShorten (TauCeti.symplecticDual C) J := Iff.rfl

theorem finrank_symplecticShorten_le_card_of_le_dual
    {C : Submodule F ((ι → F) × (ι → F))} (hC : C ≤ TauCeti.symplecticDual C) (J : Finset ι) :
    Module.finrank F (symplecticShorten C J) ≤ Jᶜ.card := by
  have hle : symplecticShorten C J ≤ TauCeti.symplecticDual (symplecticShorten C J) := by
    calc symplecticShorten C J
        ≤ symplecticShorten (TauCeti.symplecticDual C) J := symplecticShorten_mono hC J
      _ = TauCeti.symplecticDual (symplecticPuncture C J) := symplecticShorten_symplecticDual C J
      _ ≤ TauCeti.symplecticDual (symplecticShorten C J) := by
          intro v hv
          rw [TauCeti.mem_symplecticDual] at hv ⊢
          intro u hu
          exact hv u (symplecticShorten_le_symplecticPuncture C J hu)
  have hsum := finrank_add_finrank_symplecticDual (symplecticShorten C J)
  have hmono := Submodule.finrank_mono hle
  rw [Fintype.card_coe] at hsum
  omega

/-- Exact master equality relating `dim C_{(s)}^{(Jᶜ)}`, `ℓ`, `k`, and `|J|` when `J` is
qualified (`arXiv.tex:264`). -/
theorem finrank_symplecticShorten_compl_add_ell_add_k
    {C : Submodule F ((ι → F) × (ι → F))} (hC : C ≤ TauCeti.symplecticDual C) {J : Finset ι}
    (hqual : IsQualifiedSymplectic C J) :
    Module.finrank F (symplecticShorten C Jᶜ) +
        (Jᶜ.card - Module.finrank F (symplecticShorten C J)) +
        (Fintype.card ι - Module.finrank F C) =
      J.card := by
  have hC_le : Module.finrank F C ≤ Fintype.card ι := by
    have hsum := finrank_add_finrank_symplecticDual C
    have hmono := Submodule.finrank_mono hC
    omega
  have hS_le : Module.finrank F (symplecticShorten C J) ≤ Jᶜ.card :=
    finrank_symplecticShorten_le_card_of_le_dual hC J
  have hrn_dual := finrank_symplecticShorten_add_finrank_symplecticPuncture_compl
    (TauCeti.symplecticDual C) J
  rw [symplecticPuncture_symplecticDual] at hrn_dual
  have hdual_C := finrank_add_finrank_symplecticDual C
  have hdual_SJ := finrank_add_finrank_symplecticDual (symplecticShorten C Jᶜ)
  have hqual_dim : Module.finrank F (symplecticShorten (TauCeti.symplecticDual C) J) =
      Module.finrank F (symplecticShorten C J) :=
    congrArg (fun M : Submodule F ((↥Jᶜ → F) × (↥Jᶜ → F)) ↦ Module.finrank F M) hqual.symm
  have hcard_split : J.card + Jᶜ.card = Fintype.card ι := Finset.card_add_card_compl J
  have hcc : Fintype.card ↥Jᶜᶜ = J.card := by
    rw [Fintype.card_coe]
    simp
  rw [hcc] at hdual_SJ
  rw [hqual_dim] at hrn_dual
  omega

/-- Non-negativity of `|J| - k - ℓ` (`arXiv.tex:264`): `ℓ + k ≤ |J|`. -/
theorem ell_add_k_le_card
    {C : Submodule F ((ι → F) × (ι → F))} (hC : C ≤ TauCeti.symplecticDual C) {J : Finset ι}
    (hqual : IsQualifiedSymplectic C J) :
    (Jᶜ.card - Module.finrank F (symplecticShorten C J)) +
        (Fintype.card ι - Module.finrank F C) ≤
      J.card := by
  have h := finrank_symplecticShorten_compl_add_ell_add_k hC hqual
  omega

end ShortenPunctureField

section RestrictedStabilizer

variable {p : ℕ} [Fact p.Prime] {ω : ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma pow_val_add_aux {hω : IsPrimitiveRoot ω p} (a b : ZMod p) :
    ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) p
  have hpow : ω ^ (p * ((a.val + b.val) / p) + (a.val + b.val) % p) =
      ω ^ ((a.val + b.val) % p) := by
    rw [pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  rw [hdiv] at hpow
  exact hpow.symm

private noncomputable def pauliScalarIdx {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hω : IsPrimitiveRoot ω p) (g : pauliGroup p ω hω κ) : ZMod p :=
  Classical.choose (eq_pauliGroupElem_pauliToSymplectic hω g)

private lemma eq_pauliGroupElem_pauliScalarIdx {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hω : IsPrimitiveRoot ω p) (g : pauliGroup p ω hω κ) :
    g = pauliGroupElem hω (pauliScalarIdx hω g)
      (pauliToSymplectic hω g).1 (pauliToSymplectic hω g).2 :=
  Classical.choose_spec (eq_pauliGroupElem_pauliToSymplectic hω g)

private lemma pauliGroupElem_eq_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hω : IsPrimitiveRoot ω p) {i j : ZMod p} {a c b d : κ → ZMod p} :
    pauliGroupElem hω i a b = pauliGroupElem hω j c d ↔ i = j ∧ a = c ∧ b = d := by
  constructor
  · intro h
    have hinj := pauliGroupElem_injective (ι := κ) hω (show (fun x : ZMod p × _ × _ ↦
      pauliGroupElem (ι := κ) hω x.1 x.2.1 x.2.2) (i, a, b) =
        (fun x : ZMod p × _ × _ ↦
      pauliGroupElem (ι := κ) hω x.1 x.2.1 x.2.2) (j, c, d) from h)
    exact ⟨congrArg Prod.fst hinj, congrArg (fun x ↦ x.2.1) hinj, congrArg (fun x ↦ x.2.2) hinj⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Subgroup homomorphism embedding `pauliGroup` on subsystem `K : Finset ι` into `pauliGroup`
on `ι` by inserting the identity matrix on `Kᶜ`. -/
noncomputable def pauliEmbedSet (hω : IsPrimitiveRoot ω p) (K : Finset ι) :
    pauliGroup p ω hω ↥K →* pauliGroup p ω hω ι where
  toFun g :=
    pauliGroupElem hω (pauliScalarIdx hω g)
      (fun x ↦ if hx : x ∈ K then (pauliToSymplectic hω g).1 ⟨x, hx⟩ else 0)
      (fun x ↦ if hx : x ∈ K then (pauliToSymplectic hω g).2 ⟨x, hx⟩ else 0)
  map_one' := by
    apply pauliMat_injective
    have hi : pauliScalarIdx hω (1 : pauliGroup p ω hω ↥K) = 0 := by
      have hspec := eq_pauliGroupElem_pauliScalarIdx hω (1 : pauliGroup p ω hω ↥K)
      have h1 : (1 : pauliGroup p ω hω ↥K) = pauliGroupElem hω 0 0 0 :=
        pauliMat_injective (by simp)
      have heq : pauliGroupElem hω (0 : ZMod p) (0 : ↥K → ZMod p) 0 =
          pauliGroupElem hω (pauliScalarIdx hω (1 : pauliGroup p ω hω ↥K)) 0 0 := by
        calc pauliGroupElem hω (0 : ZMod p) (0 : ↥K → ZMod p) 0 = 1 := h1.symm
          _ = pauliGroupElem hω (pauliScalarIdx hω (1 : pauliGroup p ω hω ↥K))
                (pauliToSymplectic hω (1 : pauliGroup p ω hω ↥K)).1
                (pauliToSymplectic hω (1 : pauliGroup p ω hω ↥K)).2 := hspec
          _ = _ := by rw [pauliToSymplectic_one]; rfl
      exact ((pauliGroupElem_eq_iff hω).mp heq).1.symm
    rw [hi, pauliToSymplectic_one]
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
      pauliMat_pauliGroupElem, ZMod.val_zero, pow_zero, one_smul, pauliMat_one]
    have hz : (fun x : ι ↦ if _ : x ∈ K then (0 : ZMod p) else 0) = 0 := by
      ext x; split_ifs <;> rfl
    rw [hz, pauliWord_zero_zero]
  map_mul' g₁ g₂ := by
    let i₁ := pauliScalarIdx hω g₁
    let i₂ := pauliScalarIdx hω g₂
    let i₁₂ := pauliScalarIdx hω (g₁ * g₂)
    have hg₁ := eq_pauliGroupElem_pauliScalarIdx hω g₁
    have hg₂ := eq_pauliGroupElem_pauliScalarIdx hω g₂
    have hg₁₂ := eq_pauliGroupElem_pauliScalarIdx hω (g₁ * g₂)
    let a₁ := (pauliToSymplectic hω g₁).1
    let b₁ := (pauliToSymplectic hω g₁).2
    let a₂ := (pauliToSymplectic hω g₂).1
    let b₂ := (pauliToSymplectic hω g₂).2
    have hmul_sub : g₁ * g₂ = pauliGroupElem hω (i₁ + i₂ + b₁ ⬝ᵥ a₂) (a₁ + a₂) (b₁ + b₂) := by
      apply pauliMat_injective
      rw [pauliMat_mul, hg₁, hg₂]
      simp only [pauliMat_pauliGroupElem, smul_mul_smul_comm, pauliWord_mul hω.pow_eq_one,
        smul_smul, ← pow_val_add_aux (hω := hω)]
      rfl
    have hsum_i : i₁₂ = i₁ + i₂ + b₁ ⬝ᵥ a₂ := by
      have heq : pauliGroupElem hω (i₁ + i₂ + b₁ ⬝ᵥ a₂) (a₁ + a₂) (b₁ + b₂) =
          pauliGroupElem hω i₁₂ (a₁ + a₂) (b₁ + b₂) := by
        calc pauliGroupElem hω (i₁ + i₂ + b₁ ⬝ᵥ a₂) (a₁ + a₂) (b₁ + b₂) = g₁ * g₂ := hmul_sub.symm
          _ = pauliGroupElem hω i₁₂ (pauliToSymplectic hω (g₁ * g₂)).1
                (pauliToSymplectic hω (g₁ * g₂)).2 := hg₁₂
          _ = _ := by rw [pauliToSymplectic_mul]; rfl
      exact ((pauliGroupElem_eq_iff hω).mp heq).1.symm
    have hext_add : ∀ x y : ↥K → ZMod p,
        (fun i ↦ if hi : i ∈ K then (x + y) ⟨i, hi⟩ else 0) =
          (fun i ↦ if hi : i ∈ K then x ⟨i, hi⟩ else 0) +
          (fun i ↦ if hi : i ∈ K then y ⟨i, hi⟩ else 0) := by
      intro x y; ext i; by_cases hi : i ∈ K <;> simp [hi]
    have hdot :
        (fun i ↦ if hi : i ∈ K then b₁ ⟨i, hi⟩ else 0) ⬝ᵥ
          (fun i ↦ if hi : i ∈ K then a₂ ⟨i, hi⟩ else 0) = b₁ ⬝ᵥ a₂ := by
      simp only [dotProduct]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ K)]
      have h0 : ∑ i : {x : ι // x ∉ K},
          (if hx : i.1 ∈ K then b₁ ⟨i.1, hx⟩ else 0) *
            (if hx : i.1 ∈ K then a₂ ⟨i.1, hx⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [i.2]
      rw [h0, add_zero]
      rw [Subsingleton.elim (Subtype.fintype fun i ↦ i ∈ K) (Finset.Subtype.fintype K)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.2]
    apply pauliMat_injective
    rw [pauliMat_mul, show pauliScalarIdx hω (g₁ * g₂) = i₁₂ from rfl, hsum_i,
      pauliToSymplectic_mul, Prod.fst_add, Prod.snd_add,
      hext_add, hext_add, pauliMat_pauliGroupElem, pauliMat_pauliGroupElem,
      pauliMat_pauliGroupElem, smul_mul_smul_comm, pauliWord_mul hω.pow_eq_one, hdot,
      smul_smul, ← pow_val_add_aux (hω := hω), ← pow_val_add_aux (hω := hω)]

theorem pauliEmbedSet_apply_pauliGroupElem (hω : IsPrimitiveRoot ω p) (K : Finset ι)
    (i : ZMod p) (a b : ↥K → ZMod p) :
    pauliEmbedSet hω K (pauliGroupElem hω i a b) =
      pauliGroupElem hω i
        (fun x ↦ if hx : x ∈ K then a ⟨x, hx⟩ else 0)
        (fun x ↦ if hx : x ∈ K then b ⟨x, hx⟩ else 0) := by
  have hg := eq_pauliGroupElem_pauliScalarIdx hω (pauliGroupElem (ι := ↥K) hω i a b)
  have heq : pauliGroupElem hω i a b =
      pauliGroupElem hω (pauliScalarIdx hω (pauliGroupElem (ι := ↥K) hω i a b)) a b := by
    calc pauliGroupElem hω i a b
        = pauliGroupElem hω (pauliScalarIdx hω (pauliGroupElem (ι := ↥K) hω i a b))
            (pauliToSymplectic hω (pauliGroupElem (ι := ↥K) hω i a b)).1
            (pauliToSymplectic hω (pauliGroupElem (ι := ↥K) hω i a b)).2 := hg
      _ = _ := by rw [pauliToSymplectic_elem]
  have hi : pauliScalarIdx hω (pauliGroupElem (ι := ↥K) hω i a b) = i :=
    ((pauliGroupElem_eq_iff hω).mp heq).1.symm
  dsimp only [pauliEmbedSet, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [hi, pauliToSymplectic_elem]

theorem pauliEmbedSet_injective (hω : IsPrimitiveRoot ω p) (K : Finset ι) :
    Function.Injective (pauliEmbedSet hω K) := by
  intro g₁ g₂ heq
  obtain ⟨i₁, hg₁⟩ := eq_pauliGroupElem_pauliToSymplectic hω g₁
  obtain ⟨i₂, hg₂⟩ := eq_pauliGroupElem_pauliToSymplectic hω g₂
  rw [hg₁, hg₂, pauliEmbedSet_apply_pauliGroupElem, pauliEmbedSet_apply_pauliGroupElem] at heq
  obtain ⟨hi, ha', hb'⟩ := (pauliGroupElem_eq_iff hω).mp heq
  have ha : (pauliToSymplectic hω g₁).1 = (pauliToSymplectic hω g₂).1 := funext fun j ↦ by
    have haj := congrFun ha' j.1
    simpa [j.2] using haj
  have hb : (pauliToSymplectic hω g₁).2 = (pauliToSymplectic hω g₂).2 := funext fun j ↦ by
    have hbj := congrFun hb' j.1
    simpa [j.2] using hbj
  rw [hg₁, hg₂, hi, ha, hb]

theorem pauliToSymplectic_pauliEmbedSet (hω : IsPrimitiveRoot ω p) (K : Finset ι)
    (g : pauliGroup p ω hω ↥K) :
    pauliToSymplectic hω (pauliEmbedSet hω K g) =
      (fun x ↦ if hx : x ∈ K then (pauliToSymplectic hω g).1 ⟨x, hx⟩ else 0,
       fun x ↦ if hx : x ∈ K then (pauliToSymplectic hω g).2 ⟨x, hx⟩ else 0) := by
  obtain ⟨i, hg⟩ := eq_pauliGroupElem_pauliToSymplectic hω g
  nth_rw 1 [hg]
  rw [pauliEmbedSet_apply_pauliGroupElem, pauliToSymplectic_elem]

@[simp]
theorem pauliEmbedSet_pauliScalar (hω : IsPrimitiveRoot ω p) (K : Finset ι) (i : ZMod p) :
    pauliEmbedSet hω K (pauliScalar (ι := ↥K) hω i) = pauliScalar hω i := by
  have hps := eq_pauliGroupElem_pauliScalarIdx hω (pauliScalar (ι := ↥K) hω i)
  rw [pauliToSymplectic_pauliScalar] at hps
  have hmat := congrArg pauliMat hps
  simp only [pauliMat_pauliScalar, pauliMat_pauliGroupElem, Prod.fst_zero, Prod.snd_zero,
    pauliWord_zero_zero] at hmat
  have h00 := congr_fun₂ hmat (0 : ↥K → ZMod p) (0 : ↥K → ZMod p)
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
  have hi : pauliScalarIdx hω (pauliScalar (ι := ↥K) hω i) = i :=
    ZMod.val_injective p (hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h00.symm)
  apply pauliMat_injective
  dsimp only [pauliEmbedSet, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [hi, pauliToSymplectic_pauliScalar, pauliMat_pauliGroupElem, pauliMat_pauliScalar]
  have hz :
      (fun x : ι ↦ if hx : x ∈ K then (0 : (↥K → ZMod p) × (↥K → ZMod p)).1 ⟨x, hx⟩ else 0) =
      0 := by ext x; split_ifs <;> rfl
  have hz2 :
      (fun x : ι ↦ if hx : x ∈ K then (0 : (↥K → ZMod p) × (↥K → ZMod p)).2 ⟨x, hx⟩ else 0) =
      0 := by ext x; split_ifs <;> rfl
  rw [hz, hz2, pauliWord_zero_zero]

/-- Stabilizer subgroup restricted to the subsystem `K : Finset ι` (`E_{|K|}`). -/
noncomputable def restrictedStabilizer {hω : IsPrimitiveRoot ω p}
    (S : Subgroup (pauliGroup p ω hω ι)) (K : Finset ι) :
    Subgroup (pauliGroup p ω hω ↥K) :=
  S.comap (pauliEmbedSet hω K)

/-- Membership in `restrictedStabilizer S K`. -/
@[simp, grind =]
theorem mem_restrictedStabilizer_iff {hω : IsPrimitiveRoot ω p}
    {S : Subgroup (pauliGroup p ω hω ι)} {K : Finset ι} {g : pauliGroup p ω hω ↥K} :
    g ∈ restrictedStabilizer S K ↔ pauliEmbedSet hω K g ∈ S := Iff.rfl

/-- `restrictedStabilizer S K` is commutative whenever `S` is a stabilizer. -/
theorem isStabilizer_restrictedStabilizer {hω : IsPrimitiveRoot ω p}
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) (K : Finset ι) :
    IsStabilizer (restrictedStabilizer S K) := by
  rw [isStabilizer_def] at hS ⊢
  intro g hg h hh
  exact pauliEmbedSet_injective hω K (by
    rw [map_mul, map_mul]
    exact hS _ hg _ hh)

/-- Restricted compatible character on `restrictedStabilizer S K`. -/
noncomputable def restrictedChar {hω : IsPrimitiveRoot ω p}
    (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ) (K : Finset ι) :
    restrictedStabilizer S K →* ℂˣ where
  toFun g := χ ⟨pauliEmbedSet hω K g.1, g.2⟩
  map_one' := by
    have h1 : (⟨pauliEmbedSet hω K (1 : restrictedStabilizer S K).1,
        (1 : restrictedStabilizer S K).2⟩ : S) = 1 :=
      Subtype.ext (map_one _)
    rw [h1, map_one]
  map_mul' g₁ g₂ := by
    have hm : (⟨pauliEmbedSet hω K (g₁ * g₂).1, (g₁ * g₂).2⟩ : S) =
        ⟨pauliEmbedSet hω K g₁.1, g₁.2⟩ * ⟨pauliEmbedSet hω K g₂.1, g₂.2⟩ :=
      Subtype.ext (map_mul _ _ _)
    rw [hm, map_mul]

@[simp]
theorem restrictedChar_apply {hω : IsPrimitiveRoot ω p}
    (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ) (K : Finset ι)
    (g : restrictedStabilizer S K) :
    restrictedChar S χ K g = χ ⟨pauliEmbedSet hω K g.1, mem_restrictedStabilizer_iff.mp g.2⟩ := by
  rw [restrictedChar]
  rfl

theorem isCompatibleChar_restrictedChar {hω : IsPrimitiveRoot ω p}
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ)
    (K : Finset ι) :
    IsCompatibleChar (restrictedStabilizer S K) (restrictedChar S χ K) := by
  rw [isCompatibleChar_def] at hχ ⊢
  intro g i hg
  apply hχ ⟨pauliEmbedSet hω K g.1, g.2⟩ i
  dsimp only
  rw [hg, pauliEmbedSet_pauliScalar]

/-- Shortened stabilizer `S_{(s)}^{(J)} = f^{-1}(f(S)_{(s)}^{(J)})` on `↥Jᶜ` (`arXiv.tex:180`). -/
noncomputable def shortenedStabilizer {hω : IsPrimitiveRoot ω p}
    (S : Subgroup (pauliGroup p ω hω ι)) (J : Finset ι) :
    Subgroup (pauliGroup p ω hω ↥Jᶜ) :=
  restrictedStabilizer S Jᶜ

/-- Membership in `shortenedStabilizer S J`. -/
@[simp, grind =]
theorem mem_shortenedStabilizer_iff {hω : IsPrimitiveRoot ω p}
    {S : Subgroup (pauliGroup p ω hω ι)} {J : Finset ι} {g : pauliGroup p ω hω ↥Jᶜ} :
    g ∈ shortenedStabilizer S J ↔ pauliEmbedSet hω Jᶜ g ∈ S := Iff.rfl

/-- `shortenedStabilizer S J` is commutative whenever `S` is a stabilizer. -/
theorem isStabilizer_shortenedStabilizer {hω : IsPrimitiveRoot ω p}
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S) (J : Finset ι) :
    IsStabilizer (shortenedStabilizer S J) :=
  isStabilizer_restrictedStabilizer hS Jᶜ

/-- The symplectic code `f(S_{(s)}^{(J)})` equals `symplecticShorten (stabilizerCode hω S) J`. -/
@[simp]
theorem stabilizerCode_shortenedStabilizer {hω : IsPrimitiveRoot ω p}
    (S : Subgroup (pauliGroup p ω hω ι)) (J : Finset ι) :
    stabilizerCode hω (shortenedStabilizer S J) = symplecticShorten (stabilizerCode hω S) J := by
  ext v
  rw [mem_stabilizerCode_iff, mem_symplecticShorten_iff_extend, mem_stabilizerCode_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨pauliEmbedSet hω Jᶜ g, hg, pauliToSymplectic_pauliEmbedSet hω Jᶜ g⟩
  · rintro ⟨g, hg, hfg⟩
    obtain ⟨i, hge⟩ := eq_pauliGroupElem_pauliToSymplectic hω g
    rw [hfg] at hge
    refine ⟨pauliGroupElem hω i v.1 v.2, ?_, pauliToSymplectic_elem hω i v.1 v.2⟩
    have hsub : pauliEmbedSet hω Jᶜ (pauliGroupElem hω i v.1 v.2) = g := by
      rw [pauliEmbedSet_apply_pauliGroupElem]
      exact hge.symm
    rw [mem_shortenedStabilizer_iff, hsub]
    exact hg

/-- Restricted compatible character on `shortenedStabilizer S J`. -/
noncomputable def shortenedChar {hω : IsPrimitiveRoot ω p}
    (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ) (J : Finset ι) :
    shortenedStabilizer S J →* ℂˣ :=
  restrictedChar S χ Jᶜ

@[simp]
theorem shortenedChar_apply {hω : IsPrimitiveRoot ω p}
    (S : Subgroup (pauliGroup p ω hω ι)) (χ : S →* ℂˣ) (J : Finset ι)
    (g : shortenedStabilizer S J) :
    shortenedChar S χ J g = χ ⟨pauliEmbedSet hω Jᶜ g.1, mem_shortenedStabilizer_iff.mp g.2⟩ := by
  rw [shortenedChar, restrictedChar]
  rfl

theorem isCompatibleChar_shortenedChar {hω : IsPrimitiveRoot ω p}
    {S : Subgroup (pauliGroup p ω hω ι)} {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ)
    (J : Finset ι) :
    IsCompatibleChar (shortenedStabilizer S J) (shortenedChar S χ J) :=
  isCompatibleChar_restrictedChar hχ Jᶜ

/-- Exact complex dimension of the shortened codespace `Q(S_{(s)}^{(J)}, χ|_{S_{(s)}^{(J)}})`
equals `p ^ (Jᶜ.card - dim f(S)_{(s)}^{(J)})` (`arXiv.tex:183-184`, repaired). -/
theorem finrank_stabilizerCodespace_shortened {hω : IsPrimitiveRoot ω p}
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S)
    {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ) (J : Finset ι) :
    Module.finrank ℂ (stabilizerCodespace (shortenedStabilizer S J) (shortenedChar S χ J)) =
      p ^ (Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) := by
  rw [finrank_stabilizerCodespace (isStabilizer_shortenedStabilizer hS J)
    (isCompatibleChar_shortenedChar hχ J), stabilizerCode_shortenedStabilizer, Fintype.card_coe]

/-- Exact symplectic code dimension of `restrictedStabilizer S J` equals
`dim f(S)_{(s)}^{(Jᶜ)}`. -/
theorem finrank_stabilizerCode_restricted {hω : IsPrimitiveRoot ω p}
    (S : Subgroup (pauliGroup p ω hω ι)) (J : Finset ι) :
    Module.finrank (ZMod p) (stabilizerCode hω (restrictedStabilizer S J)) =
      Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) Jᶜ) := by
  let eSub : ↥J ≃ ↥Jᶜᶜ :=
    { toFun := fun j ↦ ⟨j.1, by simp [j.2]⟩
      invFun := fun j ↦ ⟨j.1, by simpa using j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eLin : ((↥J → ZMod p) × (↥J → ZMod p)) ≃ₗ[ZMod p]
      ((↥Jᶜᶜ → ZMod p) × (↥Jᶜᶜ → ZMod p)) :=
    { toFun := fun v ↦ (fun j ↦ v.1 (eSub.symm j), fun j ↦ v.2 (eSub.symm j))
      invFun := fun w ↦ (fun j ↦ w.1 (eSub j), fun j ↦ w.2 (eSub j))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
      map_add' := fun _ _ ↦ Prod.ext rfl rfl
      map_smul' := fun _ _ ↦ Prod.ext rfl rfl }
  have hmap : stabilizerCode hω (restrictedStabilizer S J) =
      (symplecticShorten (stabilizerCode hω S) Jᶜ).comap (eLin : _ →ₗ[ZMod p] _) := by
    ext v
    rw [Submodule.mem_comap, LinearEquiv.coe_coe, mem_stabilizerCode_iff,
      mem_symplecticShorten_iff_extend, mem_stabilizerCode_iff]
    have hext : symplecticExtend Jᶜ (eLin v) =
        (fun x ↦ if hx : x ∈ J then v.1 ⟨x, hx⟩ else 0,
         fun x ↦ if hx : x ∈ J then v.2 ⟨x, hx⟩ else 0) := by
      ext x <;> by_cases hx : x ∈ J
      · simp [symplecticExtend, hx, eLin, eSub]
      · simp [symplecticExtend, hx]
      · simp [symplecticExtend, hx, eLin, eSub]
      · simp [symplecticExtend, hx]
    rw [hext]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨pauliEmbedSet hω J g, hg, pauliToSymplectic_pauliEmbedSet hω J g⟩
    · rintro ⟨g, hg, hfg⟩
      obtain ⟨i, hge⟩ := eq_pauliGroupElem_pauliToSymplectic hω g
      rw [hfg] at hge
      refine ⟨pauliGroupElem hω i v.1 v.2, ?_, pauliToSymplectic_elem hω i v.1 v.2⟩
      have hsub : pauliEmbedSet hω J (pauliGroupElem hω i v.1 v.2) = g := by
        rw [pauliEmbedSet_apply_pauliGroupElem]
        exact hge.symm
      rw [mem_restrictedStabilizer_iff, hsub]
      exact hg
  rw [hmap, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

/-- When `J` is qualified, `Q(S_{(s)}^{(Jᶜ)})` on `↥J` has complex dimension `p ^ (ℓ + k)`
(`arXiv.tex:190-191`). -/
theorem finrank_stabilizerCodespace_restricted {hω : IsPrimitiveRoot ω p}
    {S : Subgroup (pauliGroup p ω hω ι)} (hS : IsStabilizer S)
    {χ : S →* ℂˣ} (hχ : IsCompatibleChar S χ) {J : Finset ι}
    (hqual : IsQualifiedSymplectic (stabilizerCode hω S) J) :
    Module.finrank ℂ (stabilizerCodespace (restrictedStabilizer S J) (restrictedChar S χ J)) =
      p ^ ((Jᶜ.card - Module.finrank (ZMod p) (symplecticShorten (stabilizerCode hω S) J)) +
        (Fintype.card ι - Module.finrank (ZMod p) (stabilizerCode hω S))) := by
  rw [finrank_stabilizerCodespace (isStabilizer_restrictedStabilizer hS J)
    (isCompatibleChar_restrictedChar hχ J), finrank_stabilizerCode_restricted, Fintype.card_coe]
  have hsum := finrank_symplecticShorten_compl_add_ell_add_k (stabilizerCode_le_symplecticDual hS)
    hqual
  congr 1
  omega

end RestrictedStabilizer

end Papers.arxiv_2502_06247

