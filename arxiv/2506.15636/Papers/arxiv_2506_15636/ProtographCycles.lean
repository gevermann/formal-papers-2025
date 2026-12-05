module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15636.BlockCycle

/-!
# Protograph Permutation Arrays, Orthogonality, and Unavoidable Block Cycles

Protograph permutation arrays and unavoidable totally closed block cycles (UTCBCs) for
`arXiv:2506.15636` (Sections III.A & IV.A, `main.tex:505–767, 1052–1155`): Requirement 1
(`IsOrthogonalProtographPair`, 4-way `List.TFAE`, Table I), `dualPermSeq`, Definition 1
(`protographRowX`, `protographRowZ`, `protographPermArrayX`, `protographPermArrayZ`) and binary
orthogonality, Example 3 (girth `8`), Theorem 3 UTCBCs (`utcbcBlockCycleX`, `utcbcBlockCycleZ`),
Erratum 1 (`erratum1F`, `erratum1G`), and Example 4's $2 \times 6$ grids (`utcbcVisitationGrid`).
-/

public section
namespace Papers.arxiv_2506_15636
open Matrix

/-! ### 1. Protograph Commutativity Requirement, Four-Way TFAE, and Table I -/

/-- Protograph orthogonality commutativity condition (`\label{yosei:orthogonal}`,
`\eqref{162154_15Feb25}`): `Commute (g (ℓ - j)) (f (k - ℓ))` for `ℓ : ZMod m`, `j, k : Fin J`. -/
def IsOrthogonalProtographPair (J : ℕ) {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P)) : Prop :=
  ∀ (ℓ : ZMod m) (j k : Fin J), Commute (g (ℓ - (j.val : ZMod m))) (f ((k.val : ZMod m) - ℓ))
@[grind =] theorem isOrthogonalProtographPair_iff (J : ℕ) {m P : ℕ}
    (f g : ZMod m → Equiv.Perm (ZMod P)) : IsOrthogonalProtographPair J f g ↔
      ∀ (ℓ : ZMod m) (j k : Fin J),
        Commute (g (ℓ - (j.val : ZMod m))) (f ((k.val : ZMod m) - ℓ)) := by rfl
/-- Symmetry of `IsOrthogonalProtographPair` in `(f, g)` (`\eqref{192555_14Jun25}`). -/
theorem IsOrthogonalProtographPair.symm {J m P : ℕ} {f g : ZMod m → Equiv.Perm (ZMod P)}
    (h : IsOrthogonalProtographPair J f g) : IsOrthogonalProtographPair J g f := fun ℓ j k ↦ by
  have h' := (h ((j.val : ZMod m) + (k.val : ZMod m) - ℓ) j k).symm
  rwa [show (j.val : ZMod m) + (k.val : ZMod m) - ℓ - (j.val : ZMod m) = (k.val : ZMod m) - ℓ
    by ring, show (k.val : ZMod m) - ((j.val : ZMod m) + (k.val : ZMod m) - ℓ) =
    ℓ - (j.val : ZMod m) by ring] at h'
theorem isOrthogonalProtographPair_comm (J : ℕ) {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P)) :
    IsOrthogonalProtographPair J f g ↔ IsOrthogonalProtographPair J g f :=
  ⟨IsOrthogonalProtographPair.symm, IsOrthogonalProtographPair.symm⟩
/-- Four-way equivalence (`main.tex:516–523`) between `IsOrthogonalProtographPair J f g`, the
swapped-pair form `\eqref{192555_14Jun25}`, and bounded-offset forms `\eqref{191912_14Jun25}`. -/
theorem isOrthogonalProtographPair_tfae {J m P : ℕ} (hJ : 1 ≤ J)
    (f g : ZMod m → Equiv.Perm (ZMod P)) : List.TFAE [
      IsOrthogonalProtographPair J f g,
      ∀ (ℓ : ZMod m) (j k : Fin J), Commute (f (ℓ - (j.val : ZMod m))) (g ((k.val : ZMod m) - ℓ)),
      ∀ (ℓ : ZMod m) (δ : ℤ), |δ| ≤ (J : ℤ) - 1 → Commute (f ℓ) (g (-ℓ + (δ : ZMod m))),
      ∀ (ℓ : ZMod m) (δ : ℤ), |δ| ≤ (J : ℤ) - 1 → Commute (g ℓ) (f (-ℓ + (δ : ZMod m)))] := by
  tfae_have 1 ↔ 2 := isOrthogonalProtographPair_comm J f g
  tfae_have 2 → 3 := fun h2 ℓ δ hδ ↦ by
    rw [abs_le] at hδ; rcases le_or_gt 0 δ with hnonneg | hneg
    · let j₀ : Fin J := ⟨0, by omega⟩; let k₀ : Fin J := ⟨δ.toNat, by omega⟩
      have hk : (k₀.val : ZMod m) = (δ : ZMod m) := by
        dsimp [k₀]; rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
      have hcomm := h2 ℓ j₀ k₀
      rwa [show ℓ - (j₀.val : ZMod m) = ℓ by simp [j₀],
        show (k₀.val : ZMod m) - ℓ = -ℓ + (δ : ZMod m) by rw [hk]; ring] at hcomm
    · let j₀ : Fin J := ⟨(-δ).toNat, by omega⟩; let k₀ : Fin J := ⟨0, by omega⟩
      have hj : (j₀.val : ZMod m) = ((-δ : ℤ) : ZMod m) := by
        dsimp [j₀]; rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -δ)]
      have hcomm := h2 (ℓ + (j₀.val : ZMod m)) j₀ k₀
      rwa [show ℓ + (j₀.val : ZMod m) - (j₀.val : ZMod m) = ℓ by ring,
        show (k₀.val : ZMod m) - (ℓ + (j₀.val : ZMod m)) = -ℓ + (δ : ZMod m) by
          simp only [k₀, Nat.cast_zero, hj, Int.cast_neg]; ring] at hcomm
  tfae_have 3 → 2 := fun h3 ℓ j k ↦ by
    let δ : ℤ := (k.val : ℤ) - (j.val : ℤ)
    have hcomm := h3 (ℓ - (j.val : ZMod m)) δ (abs_le.mpr ⟨by omega, by omega⟩)
    rwa [show -(ℓ - (j.val : ZMod m)) + (δ : ZMod m) = (k.val : ZMod m) - ℓ by
      simp only [δ, Int.cast_sub, Int.cast_natCast]; ring] at hcomm
  tfae_have 3 ↔ 4 := ⟨fun h3 ℓ δ hδ ↦ by
      have hc := (h3 (-ℓ + (δ : ZMod m)) δ hδ).symm
      rwa [show -(-ℓ + (δ : ZMod m)) + (δ : ZMod m) = ℓ by ring] at hc,
    fun h4 ℓ δ hδ ↦ by
      have hc := (h4 (-ℓ + (δ : ZMod m)) δ hδ).symm
      rwa [show -(-ℓ + (δ : ZMod m)) + (δ : ZMod m) = ℓ by ring] at hc⟩
  tfae_finish
private lemma isOrthogonalProtographPair_iff_commute_neg_add_int {J m P : ℕ} (hJ : 1 ≤ J)
    (f g : ZMod m → Equiv.Perm (ZMod P)) : IsOrthogonalProtographPair J f g ↔
      ∀ (ℓ : ZMod m) (δ : ℤ), |δ| ≤ (J : ℤ) - 1 → Commute (f ℓ) (g (-ℓ + (δ : ZMod m))) :=
  (isOrthogonalProtographPair_tfae hJ f g).out 1 3
/-- Direct bounded-offset commutativity rule `\eqref{191912_14Jun25}` for `1 ≤ J`. -/
theorem IsOrthogonalProtographPair.commute_neg_add_int {J m P : ℕ} (hJ : 1 ≤ J)
    {f g : ZMod m → Equiv.Perm (ZMod P)} (horth : IsOrthogonalProtographPair J f g)
    (ℓ : ZMod m) {δ : ℤ} (hδ : |δ| ≤ (J : ℤ) - 1) : Commute (f ℓ) (g (-ℓ + (δ : ZMod m))) :=
  (isOrthogonalProtographPair_iff_commute_neg_add_int hJ f g).mp horth ℓ δ hδ
private lemma commute_of_add_eq_int {m P : ℕ} {f g : ZMod m → Equiv.Perm (ZMod P)}
    (h3 : ∀ (ℓ : ZMod m) (δ : ℤ), |δ| ≤ (2 : ℤ) - 1 → Commute (f ℓ) (g (-ℓ + (δ : ZMod m))))
    {i j : ZMod m} {δ : ℤ} (hδ : |δ| ≤ (2 : ℤ) - 1) (hij : i + j = (δ : ZMod m)) :
    Commute (f i) (g j) := by
  rw [show j = -i + (δ : ZMod m) by linear_combination hij]; exact h3 i δ hδ
/-- Table I (`J = 2, L = 6`): `IsOrthogonalProtographPair 2 f g` iff all `(f i, g j)` commute. -/
theorem isOrthogonalProtographPair_two_three_iff {P : ℕ} (f g : ZMod 3 → Equiv.Perm (ZMod P)) :
    IsOrthogonalProtographPair 2 f g ↔ ∀ i j : ZMod 3, Commute (f i) (g j) := by
  rw [isOrthogonalProtographPair_iff_commute_neg_add_int (by decide) f g]
  refine ⟨fun h3 i j ↦ ?_, fun hall ℓ _ _ ↦ hall _ _⟩
  rcases (by revert i j; decide : i + j = (0 : ℤ) ∨ i + j = (1 : ℤ) ∨ i + j = (-1 : ℤ)) with
    h | h | h <;> exact commute_of_add_eq_int h3 (by decide) h
/-- Table I (`J = 2, L = 8`): `IsOrthogonalProtographPair 2 f g` iff `i + j ≠ 2 → Commute`. -/
theorem isOrthogonalProtographPair_two_four_iff {P : ℕ} (f g : ZMod 4 → Equiv.Perm (ZMod P)) :
    IsOrthogonalProtographPair 2 f g ↔ ∀ i j : ZMod 4, i + j ≠ 2 → Commute (f i) (g j) := by
  rw [isOrthogonalProtographPair_iff_commute_neg_add_int (by decide) f g]
  refine ⟨fun h3 i j hij ↦ ?_, fun htab ℓ δ hδ ↦ htab ℓ (-ℓ + (δ : ZMod 4)) ?_⟩
  · rcases (by revert i j hij; decide : i + j = (0 : ℤ) ∨ i + j = (1 : ℤ) ∨ i + j = (-1 : ℤ)) with
      h | h | h <;> exact commute_of_add_eq_int h3 (by decide) h
  · rw [abs_le] at hδ; rw [add_neg_cancel_left]
    rcases (by omega : δ = -1 ∨ δ = 0 ∨ δ = 1) with rfl | rfl | rfl <;> decide
/-- Table I (`J = 2, L = 10`): orthogonal iff `i + j ∈ {0, 1, 4} → Commute (f i) (g j)`. -/
theorem isOrthogonalProtographPair_two_five_iff {P : ℕ} (f g : ZMod 5 → Equiv.Perm (ZMod P)) :
    IsOrthogonalProtographPair 2 f g ↔
      ∀ i j : ZMod 5, i + j ∈ ({0, 1, 4} : Set (ZMod 5)) → Commute (f i) (g j) := by
  rw [isOrthogonalProtographPair_iff_commute_neg_add_int (by decide) f g]
  refine ⟨fun h3 i j hij ↦ ?_, fun htab ℓ δ hδ ↦ htab ℓ (-ℓ + (δ : ZMod 5)) ?_⟩
  · rcases (by revert i j hij; decide : i + j = (0 : ℤ) ∨ i + j = (1 : ℤ) ∨ i + j = (-1 : ℤ)) with
      h | h | h <;> exact commute_of_add_eq_int h3 (by decide) h
  · rw [abs_le] at hδ; rw [add_neg_cancel_left]
    rcases (by omega : δ = -1 ∨ δ = 0 ∨ δ = 1) with rfl | rfl | rfl <;> decide
/-- Dual permutation sequence `dualPermSeq h i = (h (-i))⁻¹` implementing `(f, g) ↦ (g^*, f^*)`. -/
def dualPermSeq {m P : ℕ} (h : ZMod m → Equiv.Perm (ZMod P)) (i : ZMod m) :
    Equiv.Perm (ZMod P) := (h (-i))⁻¹
theorem dualPermSeq_def {m P : ℕ} (h : ZMod m → Equiv.Perm (ZMod P)) (i : ZMod m) :
    dualPermSeq h i = (h (-i))⁻¹ := by rfl
@[simp, grind =] theorem dualPermSeq_at {m P : ℕ} (h : ZMod m → Equiv.Perm (ZMod P)) (i : ZMod m) :
    dualPermSeq h i = (h (-i))⁻¹ := by rfl
@[simp] theorem dualPermSeq_dualPermSeq {m P : ℕ} (h : ZMod m → Equiv.Perm (ZMod P)) :
    dualPermSeq (dualPermSeq h) = h := by ext i x; simp
@[simp] theorem isOrthogonalProtographPair_dualPermSeq_iff (J : ℕ) {m P : ℕ}
    (f g : ZMod m → Equiv.Perm (ZMod P)) :
    IsOrthogonalProtographPair J (dualPermSeq g) (dualPermSeq f) ↔
      IsOrthogonalProtographPair J f g :=
  ⟨fun hd ℓ j k ↦ by
    have hc := (commute_inv_triple (hd ℓ k j)).1.symm
    rwa [dualPermSeq_at, dualPermSeq_at, inv_inv, inv_inv, neg_sub, neg_sub] at hc,
   fun h ℓ j k ↦ by
    simp only [dualPermSeq_at, neg_sub]; exact (commute_inv_triple (h ℓ k j)).1.symm⟩

/-! ### 2. Protograph Arrays $\hat{H}_X, \hat{H}_Z$ and Binary Orthogonality -/

section ProtographArrays
variable {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P))
/-- Extended single-block-row $X$-array $\hat{H}_X^{(k)} = (f_{\ell-k} \mid g_{\ell-k})$. -/
def protographRowX (k : ZMod m) : ZMod m ⊕ ZMod m → Equiv.Perm (ZMod P)
  | Sum.inl ℓ => f (ℓ - k) | Sum.inr ℓ => g (ℓ - k)
@[simp, grind =] theorem protographRowX_inl (k ℓ : ZMod m) :
    protographRowX f g k (Sum.inl ℓ) = f (ℓ - k) := by rfl
@[simp, grind =] theorem protographRowX_inr (k ℓ : ZMod m) :
    protographRowX f g k (Sum.inr ℓ) = g (ℓ - k) := by rfl
/-- Extended single-block-row $Z$-array $\hat{H}_Z^{(k)} = (g_{-(\ell-k)}^{-1} \mid
f_{-(\ell-k)}^{-1})$. -/
def protographRowZ (k : ZMod m) : ZMod m ⊕ ZMod m → Equiv.Perm (ZMod P)
  | Sum.inl ℓ => (g (-(ℓ - k)))⁻¹ | Sum.inr ℓ => (f (-(ℓ - k)))⁻¹
@[simp, grind =] theorem protographRowZ_inl (k ℓ : ZMod m) :
    protographRowZ f g k (Sum.inl ℓ) = (g (-(ℓ - k)))⁻¹ := by rfl
@[simp, grind =] theorem protographRowZ_inr (k ℓ : ZMod m) :
    protographRowZ f g k (Sum.inr ℓ) = (f (-(ℓ - k)))⁻¹ := by rfl
theorem protographRowZ_eq_protographRowX_dualPermSeq (k : ZMod m) :
    protographRowZ f g k = protographRowX (dualPermSeq g) (dualPermSeq f) k := by
  ext (_ | _) <;> rfl
/-- The `r`-th binary row vector $\underline{h}_{k,r}$ of $\hat{H}_X^{(k)}$ (`main.tex:1151`). -/
def protographRowVecX (k : ZMod m) (r : ZMod P) : (ZMod m ⊕ ZMod m) × ZMod P → ZMod 2 :=
  expandPermArray (fun _ : Unit ↦ protographRowX f g k) ((), r)
theorem protographRowVecX_def (k : ZMod m) (r : ZMod P) : protographRowVecX f g k r =
    expandPermArray (fun _ : Unit ↦ protographRowX f g k) ((), r) := by rfl
@[simp, grind =] theorem protographRowVecX_apply (k : ZMod m) (r : ZMod P)
    (q : (ZMod m ⊕ ZMod m) × ZMod P) :
    protographRowVecX f g k r q = if protographRowX f g k q.1 q.2 = r then 1 else 0 :=
  expandPermArray_apply _ ((), r) q
/-- The `r`-th binary row vector of $\hat{H}_Z^{(k)}$. -/
def protographRowVecZ (k : ZMod m) (r : ZMod P) : (ZMod m ⊕ ZMod m) × ZMod P → ZMod 2 :=
  expandPermArray (fun _ : Unit ↦ protographRowZ f g k) ((), r)
theorem protographRowVecZ_def (k : ZMod m) (r : ZMod P) : protographRowVecZ f g k r =
    expandPermArray (fun _ : Unit ↦ protographRowZ f g k) ((), r) := by rfl
@[simp, grind =] theorem protographRowVecZ_apply (k : ZMod m) (r : ZMod P)
    (q : (ZMod m ⊕ ZMod m) × ZMod P) :
    protographRowVecZ f g k r q = if protographRowZ f g k q.1 q.2 = r then 1 else 0 :=
  expandPermArray_apply _ ((), r) q
theorem protographRowVecZ_eq_protographRowVecX_dualPermSeq (k : ZMod m) (r : ZMod P) :
    protographRowVecZ f g k r = protographRowVecX (dualPermSeq g) (dualPermSeq f) k r := by
  simp only [protographRowVecZ_def, protographRowVecX_def,
    protographRowZ_eq_protographRowX_dualPermSeq]
end ProtographArrays

section FullProtographArrays
variable (J : ℕ) {m P : ℕ} (f g : ZMod m → Equiv.Perm (ZMod P))
/-- Full $J \times L$ ($L = 2m$) protograph $X$-array $\hat{H}_X$ (`\eqref{113347_20May25}`). -/
def protographPermArrayX : Fin J → ZMod m ⊕ ZMod m → Equiv.Perm (ZMod P) :=
  fun j ↦ protographRowX f g (j.val : ZMod m)
theorem protographPermArrayX_def (j : Fin J) :
    protographPermArrayX J f g j = protographRowX f g (j.val : ZMod m) := by rfl
@[simp, grind =] theorem protographPermArrayX_inl (j : Fin J) (ℓ : ZMod m) :
    protographPermArrayX J f g j (Sum.inl ℓ) = f (ℓ - (j.val : ZMod m)) := by rfl
@[simp, grind =] theorem protographPermArrayX_inr (j : Fin J) (ℓ : ZMod m) :
    protographPermArrayX J f g j (Sum.inr ℓ) = g (ℓ - (j.val : ZMod m)) := by rfl
/-- Full $J \times L$ ($L = 2m$) protograph $Z$-array $\hat{H}_Z$. -/
def protographPermArrayZ : Fin J → ZMod m ⊕ ZMod m → Equiv.Perm (ZMod P) :=
  fun j ↦ protographRowZ f g (j.val : ZMod m)
theorem protographPermArrayZ_def (j : Fin J) :
    protographPermArrayZ J f g j = protographRowZ f g (j.val : ZMod m) := by rfl
@[simp, grind =] theorem protographPermArrayZ_inl (j : Fin J) (ℓ : ZMod m) :
    protographPermArrayZ J f g j (Sum.inl ℓ) = (g (-(ℓ - (j.val : ZMod m))))⁻¹ := by rfl
@[simp, grind =] theorem protographPermArrayZ_inr (j : Fin J) (ℓ : ZMod m) :
    protographPermArrayZ J f g j (Sum.inr ℓ) = (f (-(ℓ - (j.val : ZMod m))))⁻¹ := by rfl
theorem protographPermArrayZ_eq_protographPermArrayX_dualPermSeq :
    protographPermArrayZ J f g = protographPermArrayX J (dualPermSeq g) (dualPermSeq f) := by
  ext j (_ | _) <;> rfl
end FullProtographArrays

/-- Periodicity (`main.tex:626–629`): for $m = 3$, $\hat{H}_X^{(2)} = \hat{H}_X^{(-1)}$ and
$\hat{H}_Z^{(2)} = \hat{H}_Z^{(-1)}$. -/
theorem protographRowX_two_eq_neg_one {P : ℕ} (f g : ZMod 3 → Equiv.Perm (ZMod P)) :
    protographRowX f g 2 = protographRowX f g (-1) := congrArg (protographRowX f g) (by decide)
theorem protographRowZ_two_eq_neg_one {P : ℕ} (f g : ZMod 3 → Equiv.Perm (ZMod P)) :
    protographRowZ f g 2 = protographRowZ f g (-1) := congrArg (protographRowZ f g) (by decide)

section ProtographOrthogonality
variable {m P : ℕ} [NeZero m] [NeZero P]
private lemma sum_zmod_protograph_cancel (f g : ZMod m → Equiv.Perm (ZMod P)) (j k : ZMod m)
    (hcomm : ∀ ℓ : ZMod m, Commute (g (ℓ - j)) (f (k - ℓ))) :
    (∑ c : ZMod m ⊕ ZMod m,
      Matrix.permMatrixHom (R := ZMod 2) (protographRowX f g j c * (protographRowZ f g k c)⁻¹)) =
      0 := by
  rw [Fintype.sum_sum_type]; simp only [protographRowX_inl, protographRowX_inr, protographRowZ_inl,
    protographRowZ_inr, inv_inv, neg_sub]
  have hcomm_sum : (∑ ℓ : ZMod m, Matrix.permMatrixHom (R := ZMod 2) (g (ℓ - j) * f (k - ℓ))) =
      ∑ ℓ : ZMod m, Matrix.permMatrixHom (R := ZMod 2) (f (k - ℓ) * g (ℓ - j)) :=
    Finset.sum_congr rfl fun ℓ _ ↦ congrArg _ (hcomm ℓ).eq
  let e : ZMod m ≃ ZMod m :=
    ⟨fun ℓ ↦ k + j - ℓ, fun ℓ ↦ k + j - ℓ, fun _ ↦ by ring, fun _ ↦ by ring⟩
  have hreidx : (∑ ℓ : ZMod m, Matrix.permMatrixHom (R := ZMod 2) (f (k - ℓ) * g (ℓ - j))) =
      ∑ ℓ : ZMod m, Matrix.permMatrixHom (R := ZMod 2) (f (ℓ - j) * g (k - ℓ)) :=
    (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun _ _ ↦ by dsimp [e]; congr 2 <;> ring)
  rw [hcomm_sum, hreidx]; ext r₁ r₂
  simp only [Matrix.add_apply, Matrix.zero_apply]; exact CharTwo.add_self_eq_zero _
/-- Binary orthogonality `\eqref{222558_20May25}`: $\hat{H}_X \hat{H}_Z^\top = 0$ over `ZMod 2`. -/
theorem expandPermArray_protographPermArrayX_mul_transpose_Z (J : ℕ)
    (f g : ZMod m → Equiv.Perm (ZMod P)) (horth : IsOrthogonalProtographPair J f g) :
    expandPermArray (protographPermArrayX J f g) *
      (expandPermArray (protographPermArrayZ J f g))ᵀ = 0 :=
  (expandPermArray_mul_transpose_eq_zero_iff _ _).mpr fun j₁ j₂ ↦
    sum_zmod_protograph_cancel f g (j₁.val : ZMod m) (j₂.val : ZMod m) fun ℓ ↦ horth ℓ j₁ j₂
/-- Row orthogonality `\eqref{144630_21May25}` / `\eqref{222820_20May25}`: `protographRowVecX` lies
in the binary kernel of $\hat{H}_Z$ whenever `Commute (f (ℓ - k)) (g (j.val - ℓ))` holds. -/
theorem mulVec_protographPermArrayZ_protographRowVecX_eq_zero (J : ℕ)
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ (j : Fin J) (ℓ : ZMod m), Commute (f (ℓ - k)) (g ((j.val : ZMod m) - ℓ))) :
    (expandPermArray (protographPermArrayZ J f g)).mulVec (protographRowVecX f g k r) = 0 := by
  ext ⟨j, r'⟩
  have hsum := sum_zmod_protograph_cancel f g k (j.val : ZMod m) fun ℓ ↦ by
    have hc := (hcomm j (k + (j.val : ZMod m) - ℓ)).symm
    rwa [show k + (j.val : ZMod m) - ℓ - k = (j.val : ZMod m) - ℓ by ring,
      show (j.val : ZMod m) - (k + (j.val : ZMod m) - ℓ) = ℓ - k by ring] at hc
  have hentry := congr_fun (congr_fun hsum r) r'
  rw [Matrix.sum_apply, Matrix.zero_apply] at hentry
  rw [Pi.zero_apply, ← hentry, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [permMatrixHom_mul, ← transpose_permMatrixHom, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.transpose_apply, permMatrixHom_entry, permMatrixHom_entry,
    expandPermArray_apply, protographRowVecX_apply, protographPermArrayZ_def, mul_comm]
/-- Dual row orthogonality: $\hat{H}_X$ annihilates `protographRowVecZ f g k r` under dual
commutativity. -/
theorem mulVec_protographPermArrayX_protographRowVecZ_eq_zero (J : ℕ)
    (f g : ZMod m → Equiv.Perm (ZMod P)) (k : ZMod m) (r : ZMod P)
    (hcomm : ∀ (j : Fin J) (ℓ : ZMod m), Commute (g (k - ℓ)) (f (ℓ - (j.val : ZMod m)))) :
    (expandPermArray (protographPermArrayX J f g)).mulVec (protographRowVecZ f g k r) = 0 := by
  have hd : protographPermArrayX J f g = protographPermArrayZ J (dualPermSeq g) (dualPermSeq f) :=
    by rw [protographPermArrayZ_eq_protographPermArrayX_dualPermSeq,
         dualPermSeq_dualPermSeq, dualPermSeq_dualPermSeq]
  rw [hd, protographRowVecZ_eq_protographRowVecX_dualPermSeq]
  refine mulVec_protographPermArrayZ_protographRowVecX_eq_zero J _ _ k r fun j ℓ ↦ ?_
  simp only [dualPermSeq_at, neg_sub]; exact (commute_inv_triple (hcomm j ℓ)).1
/-- Under `IsOrthogonalProtographPair 2`, $\hat{H}_Z \underline{h}_{k,r} = 0$ for $k=0,1$. -/
theorem mulVec_protographPermArrayZ_protographRowVecX_of_zero_or_one
    (f g : ZMod m → Equiv.Perm (ZMod P)) (horth : IsOrthogonalProtographPair 2 f g)
    {k : ZMod m} (hk : k = 0 ∨ k = 1) (r : ZMod P) :
    (expandPermArray (protographPermArrayZ 2 f g)).mulVec (protographRowVecX f g k r) = 0 := by
  refine mulVec_protographPermArrayZ_protographRowVecX_eq_zero 2 f g k r fun j ℓ ↦ ?_
  fin_cases j <;> rcases hk with rfl | rfl
  · simpa using horth.commute_neg_add_int (by decide) ℓ (δ := 0) (by decide)
  · simpa [sub_eq_add_neg, add_comm] using
      horth.commute_neg_add_int (by decide) (ℓ - 1) (δ := -1) (by decide)
  · simpa [sub_eq_add_neg, add_comm] using
      horth.commute_neg_add_int (by decide) ℓ (δ := 1) (by decide)
  · simpa using horth.commute_neg_add_int (by decide) (ℓ - 1) (δ := 0) (by decide)
/-- For $m = 3$, `IsOrthogonalProtographPair 2` implies $\hat{H}_Z \underline{h}_{k,r} = 0$. -/
theorem mulVec_protographPermArrayZ_protographRowVecX_three
    (f g : ZMod 3 → Equiv.Perm (ZMod P)) (horth : IsOrthogonalProtographPair 2 f g)
    (k : ZMod 3) (r : ZMod P) :
    (expandPermArray (protographPermArrayZ 2 f g)).mulVec (protographRowVecX f g k r) = 0 :=
  mulVec_protographPermArrayZ_protographRowVecX_eq_zero 2 f g k r fun _ _ ↦
    (isOrthogonalProtographPair_two_three_iff f g).mp horth _ _
end ProtographOrthogonality

/-! ### 3. Clean Two-Row Constructor, Four-Cycle Criterion, and Example 3 -/

section TwoRowConstructor
private lemma prod_ofFn_two_mul {M : Type*} [Monoid M] : ∀ (d : ℕ) (g : Fin (2 * d) → M),
    (List.ofFn g).prod =
      (List.ofFn fun s : Fin d ↦ g ⟨2 * s.val, by omega⟩ * g ⟨2 * s.val + 1, by omega⟩).prod
  | 0, _ => rfl
  | d + 1, g => by
    let g' : Fin (2 * d + 1 + 1) → M := fun i ↦ g ⟨i.val, by omega⟩
    have hg : List.ofFn g = List.ofFn g' := List.ext_getElem (by simp [Nat.mul_add]) fun _ _ _ ↦ rfl
    have htail : (List.ofFn fun i : Fin (2 * d) ↦ g' i.succ.succ) =
        List.ofFn fun i : Fin (2 * d) ↦ g ⟨i.val + 2, by omega⟩ :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp [g', show i + 1 + 1 = i + 2 by omega]
    rw [hg, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← mul_assoc, htail,
      prod_ofFn_two_mul d (fun i ↦ g ⟨i.val + 2, by omega⟩), List.ofFn_succ, List.prod_cons]
    exact congrArg₂ (· * ·) (by congr 1)
      (congrArg List.prod (congrArg List.ofFn (funext fun _ ↦ by congr 1)))
/-- Module-clean constructor for a block cycle of length `4 * d` in a 2-row (`Fin 2`) array. -/
def twoRowBlockCycle {κ : Type*} {d : ℕ} (hd : 1 ≤ d) (cols : Fin (2 * d) → κ)
    (hcols : ∀ t : Fin (2 * d),
      cols ⟨(t.val + 1) % (2 * d), Nat.mod_lt _ (Nat.mul_pos Nat.two_pos hd)⟩ ≠ cols t) :
    BlockCycle (Fin 2) κ (2 * d) where
  two_le := Nat.le_mul_of_pos_right 2 hd
  rowIdx t := ⟨t.val % 2, Nat.mod_lt _ Nat.two_pos⟩
  colIdx := cols
  col_step_ne := hcols
  row_step_ne t heq := by
    have hval := congr_arg Fin.val heq; dsimp only at hval
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 d)] at hval; omega
@[simp, grind =] theorem twoRowBlockCycle_rowIdx {κ : Type*} {d : ℕ} (hd : 1 ≤ d)
    (cols : Fin (2 * d) → κ) (hcols : ∀ t : Fin (2 * d),
      cols ⟨(t.val + 1) % (2 * d), Nat.mod_lt _ (Nat.mul_pos Nat.two_pos hd)⟩ ≠ cols t)
    (t : Fin (2 * d)) :
    (twoRowBlockCycle hd cols hcols).rowIdx t = ⟨t.val % 2, Nat.mod_lt _ Nat.two_pos⟩ := by rfl
@[simp, grind =] theorem twoRowBlockCycle_colIdx {κ : Type*} {d : ℕ} (hd : 1 ≤ d)
    (cols : Fin (2 * d) → κ) (hcols : ∀ t : Fin (2 * d),
      cols ⟨(t.val + 1) % (2 * d), Nat.mod_lt _ (Nat.mul_pos Nat.two_pos hd)⟩ ≠ cols t) :
    (twoRowBlockCycle hd cols hcols).colIdx = cols := by rfl
/-- Paired (`⇒`) formula for the inverse composite permutation of `twoRowBlockCycle`. -/
theorem inv_compositePerm_twoRowBlockCycle {κ ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    (cols : Fin (2 * d) → κ) (hcols : ∀ t : Fin (2 * d),
      cols ⟨(t.val + 1) % (2 * d), Nat.mod_lt _ (Nat.mul_pos Nat.two_pos hd)⟩ ≠ cols t)
    (H : Fin 2 → κ → Equiv.Perm ι) :
    ((twoRowBlockCycle hd cols hcols).compositePerm H)⁻¹ = (List.ofFn fun s : Fin d ↦
      (H 0 (cols ⟨2 * s.val, Nat.mul_lt_mul_of_pos_left s.isLt Nat.two_pos⟩))⁻¹ *
        H 0 (cols ⟨2 * s.val + 1, Nat.mul_le_mul_left 2 s.isLt⟩) *
        ((H 1 (cols ⟨2 * s.val + 1, Nat.mul_le_mul_left 2 s.isLt⟩))⁻¹ *
          H 1 (cols ⟨(2 * s.val + 2) % (2 * d),
            Nat.mod_lt _ (Nat.mul_pos Nat.two_pos hd)⟩))).prod := by
  rw [BlockCycle.inv_compositePerm, prod_ofFn_two_mul]; congr 1
  refine congrArg List.ofFn (funext fun s ↦ ?_)
  have hr0 : (twoRowBlockCycle hd cols hcols).rowIdx ⟨2 * s.val, by omega⟩ = 0 := Fin.ext (by simp)
  have hr1 : (twoRowBlockCycle hd cols hcols).rowIdx ⟨2 * s.val + 1, by omega⟩ = 1 :=
    Fin.ext (by simp [Nat.add_mod])
  have hn0 : (twoRowBlockCycle hd cols hcols).nextIdx ⟨2 * s.val, by omega⟩ =
      ⟨2 * s.val + 1, Nat.mul_le_mul_left 2 s.isLt⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 * s.val + 1 < 2 * d)])
  have hn1 : (twoRowBlockCycle hd cols hcols).nextIdx ⟨2 * s.val + 1, by omega⟩ =
      ⟨(2 * s.val + 2) % (2 * d), Nat.mod_lt _ (Nat.mul_pos Nat.two_pos hd)⟩ :=
    Fin.ext (by simp [Nat.add_assoc])
  rw [hr0, hr1, hn0, hn1]; rfl
/-- A 2-row permutation array `H : Fin 2 → κ → Equiv.Perm ι` has extended Tanner girth at least
`8` whenever `(H 1 c₀)⁻¹ * H 1 c₁ * ((H 0 c₁)⁻¹ * H 0 c₀)` is fixed-point-free for `c₀ ≠ c₁`. -/
theorem eight_le_egirth_tannerGraph_expandPermArray_of_two_row {κ ι : Type*} [DecidableEq ι]
    (H : Fin 2 → κ → Equiv.Perm ι)
    (hno4 : ∀ c₀ c₁ : κ, c₀ ≠ c₁ → ∀ x : ι,
      ((H 1 c₀)⁻¹ * H 1 c₁ * ((H 0 c₁)⁻¹ * H 0 c₀)) x ≠ x) :
    8 ≤ (tannerGraph (expandPermArray H)).egirth := by
  rw [egirth_tannerGraph_expandPermArray]
  refine le_iInf fun n ↦ le_iInf fun B ↦ le_iInf fun hB ↦ ?_
  rcases (B.isClosed_iff H).mp hB with ⟨x, hx⟩
  rcases eq_or_lt_of_le B.two_le with rfl | hgt
  · exfalso
    have hc01 : B.colIdx 1 ≠ B.colIdx 0 := by simpa using B.col_step_ne 0
    have hr01 : B.rowIdx 1 ≠ B.rowIdx 0 := by simpa using B.row_step_ne 0
    rw [BlockCycle.compositePerm_def] at hx
    simp only [List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one, List.ofFn_zero,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons,
      List.prod_nil, mul_one, Equiv.Perm.mul_apply, BlockCycle.stepPerm_apply] at hx
    rw [show B.nextIdx 0 = 1 from Fin.ext (by simp),
      show B.nextIdx 1 = 0 from Fin.ext (by simp)] at hx
    generalize B.rowIdx 0 = r₀, B.rowIdx 1 = r₁ at hx hr01; fin_cases r₀ <;> fin_cases r₁
    · exact hr01 rfl
    · exact hno4 (B.colIdx 0) (B.colIdx 1) hc01.symm x (by simpa [Equiv.Perm.mul_apply] using hx)
    · exact hno4 (B.colIdx 1) (B.colIdx 0) hc01 (((H 1 (B.colIdx 1))⁻¹ * H 1 (B.colIdx 0)) x)
        (by simpa [Equiv.Perm.mul_apply] using
          congrArg (fun z ↦ (H 1 (B.colIdx 1))⁻¹ (H 1 (B.colIdx 0) z)) hx)
    · exact hr01 rfl
  · rcases even_iff_exists_two_mul.mp B.even_of_fin_two with ⟨d, rfl⟩
    exact_mod_cast (show 8 ≤ 2 * (2 * d) by omega)
end TwoRowConstructor

section Example3
/-- Left-half APM sequence $\underline{f} = (5X+7, 5X+3, X+6)$ over `ZMod 8` (`main.tex:637`). -/
def example3F (k : ZMod 3) : Equiv.Perm (ZMod 8) :=
  if k = 0 then affinePerm ⟨5, 5, rfl, rfl⟩ 7
  else if k = 1 then affinePerm ⟨5, 5, rfl, rfl⟩ 3 else circulantPerm 6
/-- Right-half APM sequence $\underline{g} = (5X+7, 5X+5, 5X+7)$ over `ZMod 8` (`main.tex:638`). -/
def example3G (k : ZMod 3) : Equiv.Perm (ZMod 8) :=
  if k = 1 then affinePerm ⟨5, 5, rfl, rfl⟩ 5 else affinePerm ⟨5, 5, rfl, rfl⟩ 7
@[simp, grind =] theorem example3F_apply (k : ZMod 3) (x : ZMod 8) :
    example3F k x = if k = 0 then 5 * x + 7 else if k = 1 then 5 * x + 3 else x + 6 := by
  rcases (by revert k; decide : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp only [example3F, ↓reduceIte, (by decide : (1 : ZMod 3) ≠ 0),
      (by decide : (2 : ZMod 3) ≠ 0), (by decide : (2 : ZMod 3) ≠ 1), affinePerm_apply,
      circulantPerm_apply]
@[simp, grind =] theorem example3F_inv_apply (k : ZMod 3) (x : ZMod 8) :
    (example3F k)⁻¹ x = if k = 0 then 5 * x + 5 else if k = 1 then 5 * x + 1 else x + 2 := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, example3F_apply]; revert k x; decide
@[simp, grind =] theorem example3G_apply (k : ZMod 3) (x : ZMod 8) :
    example3G k x = if k = 1 then 5 * x + 5 else 5 * x + 7 := by
  rcases (by revert k; decide : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp only [example3G, ↓reduceIte, (by decide : (0 : ZMod 3) ≠ 1),
      (by decide : (2 : ZMod 3) ≠ 1), affinePerm_apply]
@[simp, grind =] theorem example3G_inv_apply (k : ZMod 3) (x : ZMod 8) :
    (example3G k)⁻¹ x = if k = 1 then 5 * x + 7 else 5 * x + 5 := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, example3G_apply]; revert k x; decide
/-- Inverse formulas `(f₀⁻¹, f₁⁻¹, f₂⁻¹) = (5X+5, 5X+1, X+2)` (`main.tex:642`). -/
theorem example3F_inv :
    (example3F 0)⁻¹ = affinePerm ⟨5, 5, rfl, rfl⟩ 5 ∧
      (example3F 1)⁻¹ = affinePerm ⟨5, 5, rfl, rfl⟩ 1 ∧ (example3F 2)⁻¹ = circulantPerm 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext x; simp only [example3F_inv_apply, affinePerm_apply, circulantPerm_apply]
     revert x; decide)
/-- Inverse formulas `(g₀⁻¹, g₁⁻¹, g₂⁻¹) = (5X+5, 5X+7, 5X+5)` (`main.tex:643`). -/
theorem example3G_inv :
    (example3G 0)⁻¹ = affinePerm ⟨5, 5, rfl, rfl⟩ 5 ∧
      (example3G 1)⁻¹ = affinePerm ⟨5, 5, rfl, rfl⟩ 7 ∧
      (example3G 2)⁻¹ = affinePerm ⟨5, 5, rfl, rfl⟩ 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext x; simp only [example3G_inv_apply, affinePerm_apply]; revert x; decide)
/-- `(example3F, example3G)` satisfies `IsOrthogonalProtographPair 2`. -/
theorem isOrthogonalProtographPair_example3 : IsOrthogonalProtographPair 2 example3F example3G := by
  rw [isOrthogonalProtographPair_two_three_iff]; intro i j; ext x
  simp only [Equiv.Perm.mul_apply, example3F_apply, example3G_apply]; revert i j x; decide
private lemma isTotallyClosed_example3_four {H : Fin 2 → ZMod 3 ⊕ ZMod 3 → Equiv.Perm (ZMod 8)}
    (cols : Fin 4 → ZMod 3 ⊕ ZMod 3) (hcols : ∀ t : Fin 4, cols ⟨(t.val + 1) % 4,
      Nat.mod_lt _ (by decide)⟩ ≠ cols t)
    (heval : ∀ x : ZMod 8, ((H 0 (cols 0))⁻¹ * H 0 (cols 1) * ((H 1 (cols 1))⁻¹ * H 1 (cols 2)) *
      ((H 0 (cols 2))⁻¹ * H 0 (cols 3) * ((H 1 (cols 3))⁻¹ * H 1 (cols 0)))) x = x) :
    (twoRowBlockCycle (d := 2) (by decide) cols hcols).IsTotallyClosed H := by
  rw [BlockCycle.isTotallyClosed_iff, ← inv_eq_one, inv_compositePerm_twoRowBlockCycle]
  ext x; simpa [List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one, List.ofFn_zero] using heval x
/-- The $16 \times 48$ binary matrix $\hat{H}_X$ of `\label{ex:021639_17Apr25}` has girth `8`. -/
theorem egirth_tannerGraph_example3X_eq_eight :
    (tannerGraph (expandPermArray (protographPermArrayX 2 example3F example3G))).egirth = 8 := by
  refine le_antisymm ?_
    (eight_le_egirth_tannerGraph_expandPermArray_of_two_row _ fun c₀ c₁ h x ↦ ?_)
  · refine (isTotallyClosed_example3_four
      ![Sum.inr 0, Sum.inr 2, Sum.inr 0, (Sum.inr 1 : ZMod 3 ⊕ ZMod 3)] (by decide)
      fun x ↦ ?_).isClosed.egirth_le
    simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val, protographPermArrayX_inr,
      Equiv.Perm.mul_apply, example3G_apply, example3G_inv_apply]; revert x; decide
  · rcases c₀ with i₀ | i₀ <;> rcases c₁ with i₁ | i₁ <;>
      (simp only [Equiv.Perm.mul_apply, protographPermArrayX_inl, protographPermArrayX_inr,
        example3F_apply, example3F_inv_apply, example3G_apply, example3G_inv_apply]
       revert i₀ i₁ h x; decide)
/-- The $16 \times 48$ binary matrix $\hat{H}_Z$ of `\label{ex:021639_17Apr25}` has girth `8`. -/
theorem egirth_tannerGraph_example3Z_eq_eight :
    (tannerGraph (expandPermArray (protographPermArrayZ 2 example3F example3G))).egirth = 8 := by
  refine le_antisymm ?_
    (eight_le_egirth_tannerGraph_expandPermArray_of_two_row _ fun c₀ c₁ h x ↦ ?_)
  · refine (isTotallyClosed_example3_four
      ![Sum.inl 0, Sum.inl 1, Sum.inl 2, (Sum.inl 1 : ZMod 3 ⊕ ZMod 3)] (by decide)
      fun x ↦ ?_).isClosed.egirth_le
    simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val, protographPermArrayZ_inl,
      inv_inv, Equiv.Perm.mul_apply, example3G_apply, example3G_inv_apply]; revert x; decide
  · rcases c₀ with i₀ | i₀ <;> rcases c₁ with i₁ | i₁ <;>
      (simp only [Equiv.Perm.mul_apply, protographPermArrayZ_inl, protographPermArrayZ_inr,
        inv_inv, example3F_apply, example3F_inv_apply, example3G_apply, example3G_inv_apply]
       revert i₀ i₁ h x; decide)
end Example3

/-! ### 4. Unavoidable TCBCs, $L = 8, j = 2$ Counterexample, and $2 \times 6$ Visitation Grids -/

section UTCBC
/-- Alternating column sequence `(Sum.inl 0, Sum.inr j, Sum.inl 1, Sum.inr (j - 1), ...)`. -/
def utcbcCols (m : ℕ) (j : ZMod m) (t : Fin (2 * m)) : ZMod m ⊕ ZMod m :=
  let s : ZMod m := ((t.val / 2 : ℕ) : ZMod m)
  if t.val % 2 = 0 then Sum.inl s else Sum.inr (j - s)
theorem utcbcCols_def (m : ℕ) (j : ZMod m) (t : Fin (2 * m)) :
    utcbcCols m j t = if t.val % 2 = 0 then Sum.inl ((t.val / 2 : ℕ) : ZMod m)
      else Sum.inr (j - ((t.val / 2 : ℕ) : ZMod m)) := by rfl
@[simp, grind =] theorem utcbcCols_even {m : ℕ} (j : ZMod m) {s : ℕ} (hs : 2 * s < 2 * m) :
    utcbcCols m j ⟨2 * s, hs⟩ = Sum.inl (s : ZMod m) := by
  simp [utcbcCols, show (2 * s) / 2 = s by omega]
@[simp, grind =] theorem utcbcCols_odd {m : ℕ} (j : ZMod m) {s : ℕ} (hs : 2 * s + 1 < 2 * m) :
    utcbcCols m j ⟨2 * s + 1, hs⟩ = Sum.inr (j - (s : ZMod m)) := by
  simp [utcbcCols, show (2 * s + 1) % 2 = 1 by omega, show (2 * s + 1) / 2 = s by omega]
private lemma utcbcCols_step_ne {m : ℕ} (hm : 2 ≤ m) (j : ZMod m) (t : Fin (2 * m)) :
    utcbcCols m j ⟨(t.val + 1) % (2 * m),
      Nat.mod_lt _ (Nat.mul_pos Nat.two_pos (Nat.lt_of_lt_of_le Nat.zero_lt_two hm))⟩ ≠
      utcbcCols m j t := by
  simp only [utcbcCols, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]
  rcases Nat.mod_two_eq_zero_or_one t.val with ht | ht <;>
    simp [ht, show (t.val + 1) % 2 = 1 - t.val % 2 by omega]
/-- Length-$2L$ ($4m$) unavoidable block cycle $\underline{u}(j)$ in $\hat{H}_X$
(`\eqref{055301_4Feb25}`). -/
def utcbcBlockCycleX {m : ℕ} (hm : 2 ≤ m) (j : ZMod m) :
    BlockCycle (Fin 2) (ZMod m ⊕ ZMod m) (2 * m) :=
  twoRowBlockCycle (Nat.le_trans (by decide : 1 ≤ 2) hm) (utcbcCols m j) (utcbcCols_step_ne hm j)
/-- Length-$2L$ ($4m$) unavoidable block cycle $\underline{u}(j)$ in $\hat{H}_Z$
(`\eqref{055302_4Feb25}`). -/
def utcbcBlockCycleZ {m : ℕ} (hm : 2 ≤ m) (j : ZMod m) :
    BlockCycle (Fin 2) (ZMod m ⊕ ZMod m) (2 * m) := utcbcBlockCycleX hm j
theorem utcbcBlockCycleZ_eq_utcbcBlockCycleX {m : ℕ} (hm : 2 ≤ m) (j : ZMod m) :
    utcbcBlockCycleZ hm j = utcbcBlockCycleX hm j := by rfl
@[simp, grind =] theorem utcbcBlockCycleX_rowIdx {m : ℕ} (hm : 2 ≤ m) (j : ZMod m)
    (t : Fin (2 * m)) :
    (utcbcBlockCycleX hm j).rowIdx t = ⟨t.val % 2, Nat.mod_lt _ Nat.two_pos⟩ := by rfl
@[simp, grind =] theorem utcbcBlockCycleX_colIdx {m : ℕ} (hm : 2 ≤ m) (j : ZMod m) :
    (utcbcBlockCycleX hm j).colIdx = utcbcCols m j := by rfl
@[simp, grind =] theorem utcbcBlockCycleZ_rowIdx {m : ℕ} (hm : 2 ≤ m) (j : ZMod m)
    (t : Fin (2 * m)) :
    (utcbcBlockCycleZ hm j).rowIdx t = ⟨t.val % 2, Nat.mod_lt _ Nat.two_pos⟩ := by rfl
@[simp, grind =] theorem utcbcBlockCycleZ_colIdx {m : ℕ} (hm : 2 ≤ m) (j : ZMod m) :
    (utcbcBlockCycleZ hm j).colIdx = utcbcCols m j := by rfl
theorem utcbcBlockCycleX_cycleLength {m : ℕ} (hm : 2 ≤ m) (j : ZMod m) :
    (utcbcBlockCycleX hm j).cycleLength = 4 * m := by simp; ring
theorem utcbcBlockCycleZ_cycleLength {m : ℕ} (hm : 2 ≤ m) (j : ZMod m) :
    (utcbcBlockCycleZ hm j).cycleLength = 4 * m := by simp; ring
/-- Along row `0` of `protographPermArrayZ 2 f g`, `utcbcBlockCycleZ hm j` traverses
`(g (-s))⁻¹ ⇒ (f (-(j - s)))⁻¹` (`\eqref{055302_4Feb25}`). -/
theorem protographPermArrayZ_utcbcBlockCycleZ_row_zero {m P : ℕ} (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) (j : ZMod m) {s : ℕ} (hs : s < m) :
    protographPermArrayZ 2 f g 0
        ((utcbcBlockCycleZ hm j).colIdx ⟨2 * s, Nat.mul_lt_mul_of_pos_left hs Nat.two_pos⟩) =
        (g (-(s : ZMod m)))⁻¹ ∧
      protographPermArrayZ 2 f g 0
        ((utcbcBlockCycleZ hm j).colIdx ⟨2 * s + 1, Nat.mul_le_mul_left 2 hs⟩) =
        (f (-(j - (s : ZMod m))))⁻¹ := by simp

private lemma list_ofFn_telescope_inv_right {G : Type*} [Group G] :
    ∀ (k : ℕ) (u : ℕ → G),
      (List.ofFn fun s : Fin k ↦ u s.val * (u (s.val + 1))⁻¹).prod = u 0 * (u k)⁻¹
  | 0, _ => by simp
  | k + 1, u => by
    rw [List.ofFn_succ, List.prod_cons, Fin.val_zero, zero_add]
    have htail : (List.ofFn fun i : Fin k ↦ u i.succ.val * (u (i.succ.val + 1))⁻¹) =
        List.ofFn fun i : Fin k ↦ u (i.val + 1) * (u (i.val + 1 + 1))⁻¹ := rfl
    rw [htail, list_ofFn_telescope_inv_right k (fun n ↦ u (n + 1))]; group

/-- **Unavoidable TCBC Theorem (`\label{teiri:002234_11Feb25}`, $X$-form)**: if `f ℓ` commutes with
`g (j - ℓ)` and `g (j - 1 - ℓ)` for all `ℓ : ZMod m`, then `utcbcBlockCycleX hm j` is totally
closed in `protographPermArrayX 2 f g`. -/
theorem isTotallyClosed_utcbcBlockCycleX {m P : ℕ} (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) (j : ZMod m)
    (hcomm : ∀ ℓ : ZMod m, Commute (f ℓ) (g (j - ℓ)) ∧ Commute (f ℓ) (g (j - 1 - ℓ))) :
    (utcbcBlockCycleX hm j).IsTotallyClosed (protographPermArrayX 2 f g) := by
  rw [BlockCycle.isTotallyClosed_iff, ← inv_eq_one, utcbcBlockCycleX,
    inv_compositePerm_twoRowBlockCycle]
  have hstep : (fun s : Fin m ↦
      (protographPermArrayX 2 f g 0
        (utcbcCols m j ⟨2 * s.val, Nat.mul_lt_mul_of_pos_left s.isLt Nat.two_pos⟩))⁻¹ *
        protographPermArrayX 2 f g 0 (utcbcCols m j ⟨2 * s.val + 1, Nat.mul_le_mul_left 2 s.isLt⟩) *
        ((protographPermArrayX 2 f g 1
          (utcbcCols m j ⟨2 * s.val + 1, Nat.mul_le_mul_left 2 s.isLt⟩))⁻¹ *
          protographPermArrayX 2 f g 1 (utcbcCols m j ⟨(2 * s.val + 2) % (2 * m),
            Nat.mod_lt _ (Nat.mul_pos Nat.two_pos (Nat.le_trans (by decide) hm))⟩))) =
      fun s : Fin m ↦ g (j - (s.val : ZMod m)) * (g (j - ((s.val + 1 : ℕ) : ZMod m)))⁻¹ := by
    ext1 s
    have hmod_even : ((2 * s.val + 2) % (2 * m)) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]; omega
    have hdiv : (((2 * s.val + 2) % (2 * m)) / 2 : ℕ) % m = (s.val + 1) % m := by
      rcases eq_or_lt_of_le (show s.val + 1 ≤ m by omega) with hsm | hsm
      · rw [show 2 * s.val + 2 = 2 * m by omega, hsm, Nat.mod_self, Nat.zero_div, Nat.zero_mod,
          Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega : 2 * s.val + 2 < 2 * m),
          show (2 * s.val + 2) / 2 = s.val + 1 by omega]
    have hnext_col : utcbcCols m j ⟨(2 * s.val + 2) % (2 * m),
        Nat.mod_lt _ (Nat.mul_pos Nat.two_pos (Nat.le_trans (by decide) hm))⟩ =
        Sum.inl ((s.val + 1 : ℕ) : ZMod m) := by
      simp [utcbcCols, hmod_even, (ZMod.natCast_eq_natCast_iff _ _ m).mpr hdiv]
    rw [utcbcCols_even j _, utcbcCols_odd j _, hnext_col]
    simp only [protographPermArrayX_inl, protographPermArrayX_inr, Fin.val_zero, Nat.cast_zero,
      sub_zero, Fin.val_one, Nat.cast_one, Nat.cast_add, add_sub_cancel_right]
    obtain ⟨hc₁, hc₂⟩ := hcomm (s.val : ZMod m)
    have hc₁' := (commute_inv_triple hc₁).2.2
    have hc₂' : Commute (f (s.val : ZMod m))⁻¹ (g (j - (s.val : ZMod m) - 1))⁻¹ := by
      rw [show j - (s.val : ZMod m) - 1 = j - 1 - (s.val : ZMod m) by ring]
      exact (commute_inv_triple hc₂).1
    calc (f (s.val : ZMod m))⁻¹ * g (j - (s.val : ZMod m)) *
          ((g (j - (s.val : ZMod m) - 1))⁻¹ * f (s.val : ZMod m))
        = ((f (s.val : ZMod m))⁻¹ *
            (g (j - (s.val : ZMod m)) * (g (j - (s.val : ZMod m) - 1))⁻¹)) *
            f (s.val : ZMod m) := by group
      _ = (g (j - (s.val : ZMod m)) * (g (j - (s.val : ZMod m) - 1))⁻¹) *
            ((f (s.val : ZMod m))⁻¹ * f (s.val : ZMod m)) := by rw [(hc₁'.mul_right hc₂').eq]; group
      _ = g (j - (s.val : ZMod m)) * (g (j - ((s.val : ZMod m) + 1)))⁻¹ := by
          rw [inv_mul_cancel, mul_one, show j - (s.val : ZMod m) - 1 =
            j - ((s.val : ZMod m) + 1) by ring]
  rw [hstep, list_ofFn_telescope_inv_right m (fun n ↦ g (j - (n : ZMod m)))]; simp

/-- **Unavoidable TCBC Theorem (`\label{teiri:002234_11Feb25}`, $Z$-form)**: if `f ℓ` commutes with
`g (-j - ℓ)` and `g (1 - j - ℓ)` for all `ℓ : ZMod m`, then `utcbcBlockCycleZ hm j` is totally
closed in `protographPermArrayZ 2 f g`. -/
theorem isTotallyClosed_utcbcBlockCycleZ {m P : ℕ} (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) (j : ZMod m)
    (hcomm : ∀ ℓ : ZMod m, Commute (f ℓ) (g (-j - ℓ)) ∧ Commute (f ℓ) (g (1 - j - ℓ))) :
    (utcbcBlockCycleZ hm j).IsTotallyClosed (protographPermArrayZ 2 f g) := by
  rw [utcbcBlockCycleZ_eq_utcbcBlockCycleX,
    protographPermArrayZ_eq_protographPermArrayX_dualPermSeq]
  refine isTotallyClosed_utcbcBlockCycleX hm (dualPermSeq g) (dualPermSeq f) j fun ℓ ↦ ?_
  simp only [dualPermSeq_at, neg_sub]
  have h₁ := (commute_inv_triple (hcomm (ℓ - j)).1).1.symm
  have h₂ := (commute_inv_triple (hcomm (ℓ + 1 - j)).2).1.symm
  refine ⟨by rwa [show -j - (ℓ - j) = -ℓ by ring] at h₁, ?_⟩
  rw [show ℓ - (j - 1) = ℓ + 1 - j by ring]; rwa [show 1 - j - (ℓ + 1 - j) = -ℓ by ring] at h₂

private lemma isTotallyClosed_utcbc_of_zero_or_one {m P : ℕ} (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) (horth : IsOrthogonalProtographPair 2 f g) {j : ZMod m}
    (hj : j = 0 ∨ j = 1) :
    (utcbcBlockCycleX hm j).IsTotallyClosed (protographPermArrayX 2 f g) ∧
      (utcbcBlockCycleZ hm j).IsTotallyClosed (protographPermArrayZ 2 f g) := by
  refine ⟨isTotallyClosed_utcbcBlockCycleX hm f g j fun ℓ ↦ ?_,
    isTotallyClosed_utcbcBlockCycleZ hm f g j fun ℓ ↦ ?_⟩ <;> rcases hj with rfl | rfl
  · exact ⟨by simpa using horth.commute_neg_add_int (by decide) ℓ (δ := 0) (by decide),
      by simpa [sub_eq_add_neg, add_comm] using
        horth.commute_neg_add_int (by decide) ℓ (δ := -1) (by decide)⟩
  · exact ⟨by simpa [sub_eq_add_neg, add_comm] using
        horth.commute_neg_add_int (by decide) ℓ (δ := 1) (by decide),
      by simpa using horth.commute_neg_add_int (by decide) ℓ (δ := 0) (by decide)⟩
  · exact ⟨by simpa using horth.commute_neg_add_int (by decide) ℓ (δ := 0) (by decide),
      by simpa [sub_eq_add_neg, add_comm] using
        horth.commute_neg_add_int (by decide) ℓ (δ := 1) (by decide)⟩
  · exact ⟨by simpa [sub_eq_add_neg, add_comm] using
        horth.commute_neg_add_int (by decide) ℓ (δ := -1) (by decide),
      by simpa using horth.commute_neg_add_int (by decide) ℓ (δ := 0) (by decide)⟩
/-- Under `IsOrthogonalProtographPair 2`, $\underline{u}(0)$ is a TCBC in $\hat{H}_X, \hat{H}_Z$. -/
theorem isTotallyClosed_utcbcBlockCycleX_zero {m P : ℕ} (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) (horth : IsOrthogonalProtographPair 2 f g) :
    (utcbcBlockCycleX hm 0).IsTotallyClosed (protographPermArrayX 2 f g) ∧
      (utcbcBlockCycleZ hm 0).IsTotallyClosed (protographPermArrayZ 2 f g) :=
  isTotallyClosed_utcbc_of_zero_or_one hm f g horth (.inl rfl)
/-- Under `IsOrthogonalProtographPair 2`, $\underline{u}(1)$ is a TCBC in $\hat{H}_X, \hat{H}_Z$. -/
theorem isTotallyClosed_utcbcBlockCycleX_one {m P : ℕ} (hm : 2 ≤ m)
    (f g : ZMod m → Equiv.Perm (ZMod P)) (horth : IsOrthogonalProtographPair 2 f g) :
    (utcbcBlockCycleX hm 1).IsTotallyClosed (protographPermArrayX 2 f g) ∧
      (utcbcBlockCycleZ hm 1).IsTotallyClosed (protographPermArrayZ 2 f g) :=
  isTotallyClosed_utcbc_of_zero_or_one hm f g horth (.inr rfl)
/-- For $m = 3$ ($L = 6$), `IsOrthogonalProtographPair 2 f g` implies $\underline{u}(j)$ is a TCBC
in both $\hat{H}_X$ and $\hat{H}_Z$ for all $j \in \mathrm{ZMod}\ 3$. -/
theorem isTotallyClosed_utcbcBlockCycleX_three {P : ℕ}
    (f g : ZMod 3 → Equiv.Perm (ZMod P)) (horth : IsOrthogonalProtographPair 2 f g) (j : ZMod 3) :
    (utcbcBlockCycleX (by decide) j).IsTotallyClosed (protographPermArrayX 2 f g) ∧
      (utcbcBlockCycleZ (by decide) j).IsTotallyClosed (protographPermArrayZ 2 f g) := by
  have hall := (isOrthogonalProtographPair_two_three_iff f g).mp horth
  exact ⟨isTotallyClosed_utcbcBlockCycleX (by decide) f g j fun _ ↦ ⟨hall _ _, hall _ _⟩,
    isTotallyClosed_utcbcBlockCycleZ (by decide) f g j fun _ ↦ ⟨hall _ _, hall _ _⟩⟩
end UTCBC

section Erratum1Counterexample
/-- Counterexample APM sequence $\underline{f}$ ($J = 2, L = 8, P = 5$): $f_0(x) = 2x$, else id. -/
def erratum1F (k : ZMod 4) : Equiv.Perm (ZMod 5) :=
  if k = 0 then affinePerm ⟨2, 3, rfl, rfl⟩ 0 else affinePerm 1 0
/-- Counterexample APM sequence $\underline{g}$ ($J = 2, L = 8, P = 5$): $g_2(x) = x+1$, else id. -/
def erratum1G (k : ZMod 4) : Equiv.Perm (ZMod 5) :=
  if k = 2 then circulantPerm 1 else affinePerm 1 0
private lemma erratum1F_apply (k : ZMod 4) (x : ZMod 5) :
    erratum1F k x = if k = 0 then 2 * x else x := by by_cases hk : k = 0 <;> simp [erratum1F, hk]
private lemma erratum1F_symm_apply (k : ZMod 4) (x : ZMod 5) :
    (erratum1F k).symm x = if k = 0 then 3 * x else x := by
  rw [Equiv.symm_apply_eq, erratum1F_apply]; revert k x; decide
private lemma erratum1G_apply (k : ZMod 4) (x : ZMod 5) :
    erratum1G k x = if k = 2 then x + 1 else x := by by_cases hk : k = 2 <;> simp [erratum1G, hk]
private lemma erratum1G_symm_apply (k : ZMod 4) (x : ZMod 5) :
    (erratum1G k).symm x = if k = 2 then x - 1 else x := by
  rw [Equiv.symm_apply_eq, erratum1G_apply]; revert k x; decide
private lemma isOpen_of_inv_compositePerm_ne {P n : ℕ} {ρ κ : Type*}
    {B : BlockCycle ρ κ n} {H : ρ → κ → Equiv.Perm (ZMod P)}
    (hne : ∀ x : ZMod P, (B.compositePerm H)⁻¹ x ≠ x) : B.IsOpen H := by
  rw [BlockCycle.isOpen_iff]; intro x hx
  exact hne x (by simpa [Equiv.Perm.inv_def, Equiv.symm_apply_eq] using hx.symm)
/-- **Erratum 1 Disproof (`J = 2, L = 8, j = 2, P = 5`)**: `erratum1F` and `erratum1G` belong to
`affinePermSubgroup 5` and satisfy `IsOrthogonalProtographPair 2`, yet $\underline{u}(2)$ is open
in both $\hat{H}_X$ and $\hat{H}_Z$, and $\hat{H}_Z \underline{h}_{2,0} \ne 0$. -/
theorem erratum1_utcbc_open_and_mulVec_ne_zero :
    (∀ i : ZMod 4, erratum1F i ∈ affinePermSubgroup 5 ∧ erratum1G i ∈ affinePermSubgroup 5) ∧
      IsOrthogonalProtographPair 2 erratum1F erratum1G ∧
      (utcbcBlockCycleX (m := 4) (by decide) 2).IsOpen
        (protographPermArrayX 2 erratum1F erratum1G) ∧
      (utcbcBlockCycleZ (m := 4) (by decide) 2).IsOpen
        (protographPermArrayZ 2 erratum1F erratum1G) ∧
      (expandPermArray (protographPermArrayZ 2 erratum1F erratum1G)).mulVec
        (protographRowVecX erratum1F erratum1G 2 0) ≠ 0 := by
  refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_, isOpen_of_inv_compositePerm_ne fun x ↦ ?_,
    isOpen_of_inv_compositePerm_ne fun x ↦ ?_, fun hzero ↦ ?_⟩
  · by_cases hi : i = 0 <;> simp [erratum1F, hi]
  · by_cases hi : i = 2 <;> simp [erratum1G, hi, circulantPerm_def]
  · rw [isOrthogonalProtographPair_two_four_iff]; intro i j hij; ext x
    simp only [Equiv.Perm.mul_apply, erratum1F_apply, erratum1G_apply]; revert i j hij x; decide
  · rw [utcbcBlockCycleX, inv_compositePerm_twoRowBlockCycle]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, Function.comp_apply, Fin.isValue, Fin.val_zero,
      Fin.val_succ, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
      utcbcCols, protographPermArrayX_inl, protographPermArrayX_inr, erratum1F_apply,
      erratum1F_symm_apply, erratum1G_apply, erratum1G_symm_apply]; revert x; decide
  · rw [utcbcBlockCycleZ, utcbcBlockCycleX, inv_compositePerm_twoRowBlockCycle]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, inv_inv, Function.comp_apply, Fin.isValue,
      Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceEqDiff,
      ↓reduceIte, utcbcCols, protographPermArrayZ_inl, protographPermArrayZ_inr, erratum1F_apply,
      erratum1F_symm_apply, erratum1G_apply, erratum1G_symm_apply]; revert x; decide
  · have hval := congr_fun hzero (0, 4)
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_sum_type, expandPermArray_apply, protographRowVecX_apply,
      protographPermArrayZ_inl, protographPermArrayZ_inr, protographRowX_inl, protographRowX_inr,
      Equiv.Perm.inv_def, erratum1F_apply, erratum1F_symm_apply, erratum1G_apply,
      erratum1G_symm_apply] at hval; revert hval; decide
end Erratum1Counterexample

section VisitationGrids
/-- The `(row, col)` block visited at transition step `s : Fin (2 * n)` of a block cycle `B`. -/
def BlockCycle.visitedBlock {ρ κ : Type*} {n : ℕ} (B : BlockCycle ρ κ n)
    (s : Fin (2 * n)) : ρ × κ :=
  let t : Fin n := ⟨s.val / 2, Nat.div_lt_of_lt_mul s.isLt⟩
  if s.val % 2 = 0 then (B.rowIdx t, B.colIdx t) else (B.rowIdx t, B.colIdx (B.nextIdx t))
theorem BlockCycle.visitedBlock_def {ρ κ : Type*} {n : ℕ} (B : BlockCycle ρ κ n)
    (s : Fin (2 * n)) : B.visitedBlock s =
      let t : Fin n := ⟨s.val / 2, Nat.div_lt_of_lt_mul s.isLt⟩
      if s.val % 2 = 0 then (B.rowIdx t, B.colIdx t)
      else (B.rowIdx t, B.colIdx (B.nextIdx t)) := by rfl
@[simp, grind =] theorem BlockCycle.visitedBlock_apply {ρ κ : Type*} {n : ℕ} (B : BlockCycle ρ κ n)
    (s : Fin (2 * n)) : B.visitedBlock s =
      if s.val % 2 = 0 then (B.rowIdx ⟨s.val / 2, Nat.div_lt_of_lt_mul s.isLt⟩,
        B.colIdx ⟨s.val / 2, Nat.div_lt_of_lt_mul s.isLt⟩)
      else (B.rowIdx ⟨s.val / 2, Nat.div_lt_of_lt_mul s.isLt⟩,
        B.colIdx (B.nextIdx ⟨s.val / 2, Nat.div_lt_of_lt_mul s.isLt⟩)) := by rfl
/-- Explicit $2 \times 6$ block-visitation order grids (`0..11`) from `\label{ex:040047_23Apr25}`
(`main.tex:1121–1142`) for $j \in \{0, 1, 2\}$. -/
def utcbcVisitationGrid (j : ZMod 3) (r : Fin 2) (c : ZMod 3 ⊕ ZMod 3) : Fin 12 :=
  match j.val, r.val, c with
  | _, 0, Sum.inl x => match x.val with | 0 => 0 | 1 => 4 | _ => 8
  | _, _, Sum.inl x => match x.val with | 0 => 11 | 1 => 3 | _ => 7
  | 0, 0, Sum.inr x => match x.val with | 0 => 1 | 1 => 9 | _ => 5
  | 0, _, Sum.inr x => match x.val with | 0 => 2 | 1 => 10 | _ => 6
  | 1, 0, Sum.inr x => match x.val with | 0 => 5 | 1 => 1 | _ => 9
  | 1, _, Sum.inr x => match x.val with | 0 => 6 | 1 => 2 | _ => 10
  | _, 0, Sum.inr x => match x.val with | 0 => 9 | 1 => 5 | _ => 1
  | _, _, Sum.inr x => match x.val with | 0 => 10 | 1 => 6 | _ => 2
/-- For $m = 3$ ($L = 6$) and every $j \in \mathrm{ZMod}\ 3$, `utcbcVisitationGrid j` is the exact
two-sided inverse of `visitedBlock` on `utcbcBlockCycleX (by decide) j`. -/
theorem utcbcVisitationGrid_eq (j : ZMod 3) :
    (∀ s : Fin 12,
      let p := (utcbcBlockCycleX (m := 3) (by decide) j).visitedBlock s
      utcbcVisitationGrid j p.1 p.2 = s) ∧
    (∀ (r : Fin 2) (c : ZMod 3 ⊕ ZMod 3),
      (utcbcBlockCycleX (m := 3) (by decide) j).visitedBlock (utcbcVisitationGrid j r c) =
        (r, c)) :=
  ⟨fun s ↦ by simp only [BlockCycle.visitedBlock, BlockCycle.nextIdx_def]; revert j s; decide,
   fun r c ↦ by simp only [BlockCycle.visitedBlock, BlockCycle.nextIdx_def]; revert j r c; decide⟩
/-- For $m = 3$ ($L = 6$) and every $j \in \mathrm{ZMod}\ 3$, the 12-step traversal of
`utcbcBlockCycleX` visits every `(row, col)` block of `Fin 2 × (ZMod 3 ⊕ ZMod 3)` exactly once. -/
theorem bijective_visitedBlock_utcbcBlockCycleX_three (j : ZMod 3) :
    Function.Bijective ((utcbcBlockCycleX (m := 3) (by decide) j).visitedBlock) := by
  obtain ⟨hleft, hright⟩ := utcbcVisitationGrid_eq j
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun p ↦ utcbcVisitationGrid j p.1 p.2, hleft, fun ⟨r, c⟩ ↦ hright r c⟩
end VisitationGrids
end Papers.arxiv_2506_15636
end
