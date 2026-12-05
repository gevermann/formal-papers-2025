module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Giridhar, Philipp Vojta, Zohar
   Nussinov, Gerardo Ortiz, Andriy H. Nevidomskyy, "Algebraic Fusion in a (2+1)-dimensional
   Lattice Model with Generalized Symmetries", arXiv:2512.21436 (v1),
   https://arxiv.org/abs/2512.21436. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21436.FullGaugingTorus
public import Papers.arxiv_2512_21436.TorusGateCalculus

/-!
# 1D Transverse-Field Ising Chain Duality and NSO

Formalizes the 1+1D transverse-field Ising chain (TFIC) benchmark of `arXiv:2512.21436v1`
(`NEW-PRL.tex` L242–250, L1288–1321, and L1998):

- Physical 1D periodic TFIC on `tficPhysSpace L := QubitSpace L` (`2 ≤ L`), global $\mathbb{Z}_2$
  symmetry `tficSymmOp L`, Hamiltonian commutation, and bond-algebra no-go obstructions.
- Single-ancilla extended space `tficExtSpace L := QubitSpace (L + 1)`, explicit 4-stage Clifford
  duality unitary `uTFIC L`, involution/projector identities for
  `hatDTFIC L = uTFIC * projPlusTFIC`, and norm-preservation failure witness for
  `projDTFIC L = projPlusTFIC * hatDTFIC`.
-/

public section

open QuantumInformation
open scoped InnerProductSpace

namespace Papers.arxiv_2512_21436

private lemma zmod_one_ne_zero' {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := fun h ↦ by
  have hv := congr_arg ZMod.val h; have : NeZero n := ⟨by omega⟩
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega

private lemma zmod_natCast_eq_iff_lt {L a b : ℕ} (ha : a < L) (hb : b < L) :
    ((a : ZMod L) = (b : ZMod L)) ↔ a = b :=
  ⟨fun h ↦ by
    have hv := congr_arg ZMod.val h; have : NeZero L := ⟨by omega⟩
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv, fun h ↦ congrArg Nat.cast h⟩

private lemma zmod_neg_one_eq (L : ℕ) (hL : 1 ≤ L) :
    (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
  rw [Nat.cast_sub hL, ZMod.natCast_self, zero_sub, Nat.cast_one]

private lemma pauliZ_comm_pauliX_of_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Commute (pauliZOp a) (pauliXOp b) := by
  rw [Commute, SemiconjBy, ← pauliZProd_singleton, ← pauliXProd_singleton,
    pauliZProd_mul_pauliXProd_of_disjoint (by simp [hab])]

private lemma pauliX_comm_pauliZ_of_ne' {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Commute (pauliXOp a) (pauliZOp b) :=
  (pauliZ_comm_pauliX_of_ne hab.symm).symm

private lemma pauliZ_sq {n : ℕ} (a : Fin n) : pauliZOp a * pauliZOp a = 1 := by
  rw [← pauliZProd_singleton, pauliZProd_mul_self]

private lemma pauliX_sq {n : ℕ} (a : Fin n) : pauliXOp a * pauliXOp a = 1 := by
  rw [← pauliXProd_singleton, pauliXProd_mul_self]

section GlobalTFIC

/-- Physical Hilbert space $\mathcal{H}_{\mathrm{TFIC}} = \mathrm{QubitSpace}\,L$. -/
abbrev tficPhysSpace (L : ℕ) := QubitSpace L
/-- Canonical site index `ZMod L → Fin L` for the periodic 1D chain. -/
def tficIdx {L : ℕ} [NeZero L] (j : ZMod L) : Fin L := zmodEquivFin L j
lemma tficIdx_def {L : ℕ} [NeZero L] (j : ZMod L) : tficIdx j = zmodEquivFin L j := by rfl
lemma tficIdx_injective (L : ℕ) [NeZero L] : Function.Injective (tficIdx (L := L)) :=
  (zmodEquivFin L).injective
@[simp] lemma tficIdx_inj {L : ℕ} [NeZero L] {j₁ j₂ : ZMod L} :
    tficIdx j₁ = tficIdx j₂ ↔ j₁ = j₂ := (tficIdx_injective L).eq_iff

section GlobalTFICImplicit
variable {L : ℕ} [NeZero L]
/-- Single-site Pauli-$X_j$ on `tficPhysSpace L`. -/
def tficX (j : ZMod L) : tficPhysSpace L →ₗ[ℂ] tficPhysSpace L := pauliXOp (tficIdx j)
/-- Single-site Pauli-$Z_j$ on `tficPhysSpace L`. -/
def tficZ (j : ZMod L) : tficPhysSpace L →ₗ[ℂ] tficPhysSpace L := pauliZOp (tficIdx j)
/-- Nearest-neighbor Ising bond $Z_j Z_{j+1}$ on `tficPhysSpace L`. -/
def tficZBond (j : ZMod L) : tficPhysSpace L →ₗ[ℂ] tficPhysSpace L := tficZ j * tficZ (j + 1)
lemma tficX_def (j : ZMod L) : tficX j = pauliXOp (tficIdx j) := by rfl
lemma tficZ_def (j : ZMod L) : tficZ j = pauliZOp (tficIdx j) := by rfl
lemma tficZBond_def (j : ZMod L) : tficZBond j = tficZ j * tficZ (j + 1) := by rfl
lemma tficX_commute (j₁ j₂ : ZMod L) : Commute (tficX j₁) (tficX j₂) := by
  rw [tficX_def, tficX_def]; exact pauliXOp_commute _ _
lemma tficZ_commute (j₁ j₂ : ZMod L) : Commute (tficZ j₁) (tficZ j₂) := by
  rw [tficZ_def, tficZ_def]; exact pauliZOp_commute _ _
lemma tficZBond_commute (j₁ j₂ : ZMod L) : Commute (tficZBond j₁) (tficZBond j₂) := by
  rw [tficZBond_def, tficZBond_def]
  exact ((tficZ_commute _ _).mul_right (tficZ_commute _ _)).mul_left
    ((tficZ_commute _ _).mul_right (tficZ_commute _ _))
private lemma tficZBond_eq_pauliZProd (hL : 2 ≤ L) (j : ZMod L) :
    tficZBond j = pauliZProd {tficIdx j, tficIdx (j + 1)} := by
  have hne : tficIdx j ≠ tficIdx (j + 1) := fun h ↦
    zmod_one_ne_zero' hL (by simpa [tficIdx_inj] using h.symm)
  rw [tficZBond_def, pauliZProd_insert_of_notMem _ _ (by rw [Finset.mem_singleton]; exact hne),
    pauliZProd_singleton, tficZ_def, tficZ_def]
end GlobalTFICImplicit

/-- Global $\mathbb{Z}_2$ spin-flip symmetry $\eta = \prod_j X_j$ on `tficPhysSpace L`. -/
def tficSymmOp (L : ℕ) : tficPhysSpace L →ₗ[ℂ] tficPhysSpace L :=
  pauliXProd Finset.univ
lemma tficSymmOp_def (L : ℕ) : tficSymmOp L = pauliXProd Finset.univ := by rfl
lemma tficSymmOp_eq_noncommProd (L : ℕ) [NeZero L] : tficSymmOp L = Finset.univ.noncommProd
    (tficX (L := L)) (fun _ _ _ _ _ ↦ tficX_commute _ _) := by
  have himg : (Finset.univ : Finset (ZMod L)).image (tficIdx (L := L)) = Finset.univ := by
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨(zmodEquivFin L).symm k, (zmodEquivFin L).apply_symm_apply k⟩
  rw [tficSymmOp_def, pauliXProd_eq_noncommProd, ← himg, noncommProd_image Finset.univ
    (tficIdx (L := L)) (tficIdx_injective L) pauliXOp (fun _ _ _ _ _ ↦ pauliXOp_commute _ _)]
  exact Finset.noncommProd_congr rfl (fun j _ ↦ (tficX_def j).symm) _
lemma tficSymmOp_mul_self (L : ℕ) : tficSymmOp L * tficSymmOp L = 1 := by
  rw [tficSymmOp_def, pauliXProd_mul_self]
lemma tficSymmOp_ne_one (L : ℕ) [NeZero L] : tficSymmOp L ≠ 1 := fun h ↦ by
  have h1 : pauliXProd (Finset.univ : Finset (Fin L)) * pauliZProd ∅ =
      pauliXProd ∅ * pauliZProd ∅ := by simpa [tficSymmOp_def] using h
  have hm : (⟨0, NeZero.pos L⟩ : Fin L) ∈ (∅ : Finset (Fin L)) := by
    rw [← (pauliWord_inj h1).1]; exact Finset.mem_univ _
  simp at hm
/-- Periodic 1D TFIC Hamiltonian $H_{\mathrm{TFI}}[g] = -\sum_j (g^{-1} Z_j Z_{j+1} + g X_j)$. -/
noncomputable def tficHam (L : ℕ) [NeZero L] (g : ℝ) : tficPhysSpace L →ₗ[ℂ] tficPhysSpace L :=
  - ∑ j : ZMod L, ((g⁻¹ : ℂ) • tficZBond j + (g : ℂ) • tficX j)
lemma tficHam_def (L : ℕ) [NeZero L] (g : ℝ) :
    tficHam L g = - ∑ j : ZMod L, ((g⁻¹ : ℂ) • tficZBond j + (g : ℂ) • tficX j) := by rfl
lemma tficSymmOp_comm_tficZBond {L : ℕ} [NeZero L] (hL : 2 ≤ L) (j : ZMod L) :
    Commute (tficSymmOp L) (tficZBond j) := by
  have hne : tficIdx j ≠ tficIdx (j + 1) := fun h ↦
    zmod_one_ne_zero' hL (by simpa [tficIdx_inj] using h.symm)
  rw [Commute, SemiconjBy, tficSymmOp_def, tficZBond_eq_pauliZProd hL,
    pauliXProd_mul_pauliZProd_comm, Finset.univ_inter, Finset.card_pair hne, neg_one_sq, one_smul]
theorem tficSymmOp_comm_tficHam {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ℝ) :
    Commute (tficSymmOp L) (tficHam L g) := by
  rw [tficHam_def]; refine Commute.neg_right (Commute.sum_right Finset.univ _ _ fun j _ ↦ ?_)
  refine Commute.add_right ((tficSymmOp_comm_tficZBond hL j).smul_right _) (Commute.smul_right ?_ _)
  rw [tficSymmOp_def, tficX_def, ← pauliXProd_singleton]; exact pauliXProd_comm _ _
theorem prod_tficZBond_eq_one (L : ℕ) [NeZero L] : Finset.univ.noncommProd
    (tficZBond (L := L)) (fun _ _ _ _ _ ↦ tficZBond_commute _ _) = 1 := by
  classical
  have hrec : ∀ (S : Finset (ZMod L)) (hS : (↑S : Set (ZMod L)).Pairwise
        (Function.onFun Commute (tficZBond (L := L)))) (ψ : tficPhysSpace L)
      (x : Fin L → Bool), (S.noncommProd tficZBond hS ψ).ofLp x = (∏ j ∈ S,
        ((bitSpin (x (tficIdx j)) : ℂ) * bitSpin (x (tficIdx (j + 1))))) * ψ.ofLp x := by
    intro S hS ψ x; induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
        rw [Finset.noncommProd_insert_of_notMem S a _ hS ha, mul_apply_eq_comp, tficZBond_def,
          mul_apply_eq_comp, tficZ_def, tficZ_def, pauliZOp_apply, pauliZOp_apply, ih,
          Finset.prod_insert ha, mul_assoc, mul_assoc]
  ext ψ x
  refine (hrec Finset.univ _ ψ x).trans ?_
  have hprod : (∏ j : ZMod L, (bitSpin (x (tficIdx j)) : ℂ) *
      bitSpin (x (tficIdx (j + 1)))) = 1 := by
    have hshift : (∏ j : ZMod L, (bitSpin (x (tficIdx (j + 1))) : ℂ)) =
        ∏ j : ZMod L, (bitSpin (x (tficIdx j)) : ℂ) :=
      Fintype.prod_equiv (Equiv.addRight (1 : ZMod L))
        (fun j ↦ (bitSpin (x (tficIdx (j + 1))) : ℂ))
        (fun j ↦ (bitSpin (x (tficIdx j)) : ℂ)) (fun _ ↦ rfl)
    rw [Finset.prod_mul_distrib, hshift, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ by
      rw [← Complex.ofReal_mul, bitSpin_mul_self, Complex.ofReal_one]
  rw [hprod, one_mul]; rfl
/-- **No naive 1D TFIC bond-algebra duality**: no unital ring endomorphism maps
$Z_j Z_{j+1} \mapsto X_j$. -/
theorem no_tfic_naive_duality_ringHom (L : ℕ) [NeZero L] :
    ¬ ∃ Φ : (tficPhysSpace L →ₗ[ℂ] tficPhysSpace L) →+*
        (tficPhysSpace L →ₗ[ℂ] tficPhysSpace L), ∀ j : ZMod L, Φ (tficZBond j) = tficX j := by
  rintro ⟨Φ, hΦ⟩
  have h1 : Finset.univ.noncommProd (fun j : ZMod L ↦ Φ (tficZBond j))
      (fun _ _ _ _ _ ↦ (tficZBond_commute _ _).map Φ) = 1 :=
    (Finset.map_noncommProd _ _ _ Φ).symm.trans
      ((congr_arg Φ (prod_tficZBond_eq_one L)).trans (map_one Φ))
  have h2 : Finset.univ.noncommProd (fun j : ZMod L ↦ Φ (tficZBond j))
      (fun _ _ _ _ _ ↦ (tficZBond_commute _ _).map Φ) = tficSymmOp L := by
    rw [tficSymmOp_eq_noncommProd]; exact Finset.noncommProd_congr rfl (fun j _ ↦ hΦ j) _
  exact tficSymmOp_ne_one L (h2.symm.trans h1)
theorem no_tfic_naive_duality_algHom (L : ℕ) [NeZero L] :
    ¬ ∃ Φ : (tficPhysSpace L →ₗ[ℂ] tficPhysSpace L) →ₐ[ℂ]
        (tficPhysSpace L →ₗ[ℂ] tficPhysSpace L),
      (∀ j : ZMod L, Φ (tficZBond j) = tficX j) ∧
      (∀ j : ZMod L, Φ (tficX j) = tficZBond (j - 1)) :=
  fun ⟨Φ, hΦ, _⟩ ↦ no_tfic_naive_duality_ringHom L ⟨Φ.toRingHom, hΦ⟩
theorem no_tfic_naive_duality_unitary (L : ℕ) [NeZero L] :
    ¬ ∃ U : unitary (tficPhysSpace L →ₗ[ℂ] tficPhysSpace L), ∀ j : ZMod L,
      Unitary.conjStarAlgAut ℂ (tficPhysSpace L →ₗ[ℂ] tficPhysSpace L) U (tficZBond j) =
        tficX j := fun ⟨U, hU⟩ ↦ no_tfic_naive_duality_ringHom L
  ⟨(Unitary.conjStarAlgAut ℂ (tficPhysSpace L →ₗ[ℂ] tficPhysSpace L) U).toRingHom, hU⟩

end GlobalTFIC

section ExtendedTFIC

/-- Extended 1D TFIC Hilbert space $\tilde{\mathcal{H}}_{\mathrm{TFIC}} = \mathbb{C}^2 \otimes
\mathcal{H}_{\mathrm{TFIC}}$ with ancilla site $\sigma$ at index `L` (`NEW-PRL.tex` L243). -/
abbrev tficExtSpace (L : ℕ) := QubitSpace (L + 1)
/-- Physical site index in `tficExtSpace L`. -/
def tficExtPhysIdx {L : ℕ} [NeZero L] (j : ZMod L) : Fin (L + 1) :=
  Fin.castSucc (zmodEquivFin L j)
/-- Ancilla qubit index $\sigma$ in `tficExtSpace L`. -/
def tficExtAncIdx (L : ℕ) : Fin (L + 1) := Fin.last L
lemma tficExtPhysIdx_injective (L : ℕ) [NeZero L] :
    Function.Injective (tficExtPhysIdx (L := L)) :=
  (Fin.castSucc_injective L).comp (zmodEquivFin L).injective
@[simp] lemma tficExtPhysIdx_inj {L : ℕ} [NeZero L] {j₁ j₂ : ZMod L} :
    tficExtPhysIdx j₁ = tficExtPhysIdx j₂ ↔ j₁ = j₂ := (tficExtPhysIdx_injective L).eq_iff
@[simp] lemma tficExtPhysIdx_ne_ancIdx {L : ℕ} [NeZero L] (j : ZMod L) :
    tficExtPhysIdx j ≠ tficExtAncIdx L := Fin.castSucc_ne_last _
@[simp] lemma tficExtAncIdx_ne_physIdx {L : ℕ} [NeZero L] (j : ZMod L) :
    tficExtAncIdx L ≠ tficExtPhysIdx j := (tficExtPhysIdx_ne_ancIdx j).symm
/-- Ancilla Pauli-$\sigma^x$ on `tficExtSpace L`. -/
def tficAncX (L : ℕ) : tficExtSpace L →ₗ[ℂ] tficExtSpace L := pauliXOp (tficExtAncIdx L)
/-- Ancilla Pauli-$\sigma^z$ on `tficExtSpace L`. -/
def tficAncZ (L : ℕ) : tficExtSpace L →ₗ[ℂ] tficExtSpace L := pauliZOp (tficExtAncIdx L)
lemma tficAncX_def (L : ℕ) : tficAncX L = pauliXOp (tficExtAncIdx L) := by rfl
lemma tficAncZ_def (L : ℕ) : tficAncZ L = pauliZOp (tficExtAncIdx L) := by rfl

section ExtTFICImplicit
variable {L : ℕ} [NeZero L]
/-- Physical Pauli-$X_j$ on `tficExtSpace L`. -/
def tficExtX (j : ZMod L) : tficExtSpace L →ₗ[ℂ] tficExtSpace L := pauliXOp (tficExtPhysIdx j)
/-- Physical Pauli-$Z_j$ on `tficExtSpace L`. -/
def tficExtZ (j : ZMod L) : tficExtSpace L →ₗ[ℂ] tficExtSpace L := pauliZOp (tficExtPhysIdx j)
lemma tficExtX_def (j : ZMod L) : tficExtX j = pauliXOp (tficExtPhysIdx j) := by rfl
lemma tficExtZ_def (j : ZMod L) : tficExtZ j = pauliZOp (tficExtPhysIdx j) := by rfl
lemma tficExtX_commute (j₁ j₂ : ZMod L) : Commute (tficExtX j₁) (tficExtX j₂) := by
  rw [tficExtX_def, tficExtX_def]; exact pauliXOp_commute _ _
lemma tficExtZ_commute (j₁ j₂ : ZMod L) : Commute (tficExtZ j₁) (tficExtZ j₂) := by
  rw [tficExtZ_def, tficExtZ_def]; exact pauliZOp_commute _ _
/-- Extended TFIC bond operator: $Z_j Z_{j+1}$ for $j \ne -1$, and $Z_{-1} \sigma^z Z_0$
at the boundary bond (`NEW-PRL.tex` L245). -/
noncomputable def tficExtZBond (j : ZMod L) : tficExtSpace L →ₗ[ℂ] tficExtSpace L :=
  if j = -1 then tficExtZ j * tficAncZ L * tficExtZ (j + 1) else tficExtZ j * tficExtZ (j + 1)
lemma tficExtZBond_def (j : ZMod L) : tficExtZBond j =
    if j = -1 then tficExtZ j * tficAncZ L * tficExtZ (j + 1) else tficExtZ j * tficExtZ (j + 1) :=
  by rfl
lemma tficExtZBond_neg_one :
    tficExtZBond (-1 : ZMod L) = tficExtZ (-1 : ZMod L) * tficAncZ L * tficExtZ 0 := by
  simp [tficExtZBond_def]
lemma tficExtZBond_of_ne {j : ZMod L} (hj : j ≠ -1) :
    tficExtZBond j = tficExtZ j * tficExtZ (j + 1) := by simp [tficExtZBond_def, hj]
lemma tficExtZBond_commute (j₁ j₂ : ZMod L) : Commute (tficExtZBond j₁) (tficExtZBond j₂) := by
  have cA : ∀ a : ZMod L, Commute (tficAncZ L) (tficExtZ a) := fun a ↦ by
    rw [tficAncZ_def, tficExtZ_def]; exact pauliZOp_commute _ _
  rw [tficExtZBond_def, tficExtZBond_def]; split_ifs
  · exact (((tficExtZ_commute _ _).mul_right (cA _).symm).mul_right (tficExtZ_commute _ _)).mul_left
      ((((cA _).mul_right (pauliZOp_commute _ _)).mul_right (cA _)).mul_left
        (((tficExtZ_commute _ _).mul_right (cA _).symm).mul_right (tficExtZ_commute _ _)))
  · exact ((tficExtZ_commute _ _).mul_right (tficExtZ_commute _ _)).mul_left
      ((((cA _).mul_right (cA _)).mul_left ((tficExtZ_commute _ _).mul_right
        (tficExtZ_commute _ _))))
  · exact (((tficExtZ_commute _ _).mul_right (cA _).symm).mul_right (tficExtZ_commute _ _)).mul_left
      (((tficExtZ_commute _ _).mul_right (cA _).symm).mul_right (tficExtZ_commute _ _))
  · exact ((tficExtZ_commute _ _).mul_right (tficExtZ_commute _ _)).mul_left
      ((tficExtZ_commute _ _).mul_right (tficExtZ_commute _ _))
end ExtTFICImplicit

/-- Global physical spin-flip symmetry $\eta = \prod_j X_j$ on `tficExtSpace L`. -/
def tficExtSymmOp (L : ℕ) [NeZero L] : tficExtSpace L →ₗ[ℂ] tficExtSpace L :=
  pauliXProd (Finset.univ.image (tficExtPhysIdx (L := L)))
lemma tficExtSymmOp_def (L : ℕ) [NeZero L] :
    tficExtSymmOp L = pauliXProd (Finset.univ.image (tficExtPhysIdx (L := L))) := by rfl
lemma tficExtSymmOp_eq_noncommProd (L : ℕ) [NeZero L] : tficExtSymmOp L =
    Finset.univ.noncommProd (tficExtX (L := L)) (fun _ _ _ _ _ ↦ tficExtX_commute _ _) := by
  rw [tficExtSymmOp_def, pauliXProd_eq_noncommProd, noncommProd_image Finset.univ
    (tficExtPhysIdx (L := L)) (tficExtPhysIdx_injective L) pauliXOp
    (fun _ _ _ _ _ ↦ pauliXOp_commute _ _)]
  exact Finset.noncommProd_congr rfl (fun j _ ↦ (tficExtX_def j).symm) _
lemma tficExtSymmOp_mul_self (L : ℕ) [NeZero L] : tficExtSymmOp L * tficExtSymmOp L = 1 := by
  rw [tficExtSymmOp_def, pauliXProd_mul_self]
/-- Extended TFIC Hamiltonian $\tilde H_{\mathrm{TFI}}[g]$ on `tficExtSpace L`. -/
noncomputable def tficExtHam (L : ℕ) [NeZero L] (g : ℝ) : tficExtSpace L →ₗ[ℂ] tficExtSpace L :=
  - ∑ j : ZMod L, ((g⁻¹ : ℂ) • tficExtZBond j + (g : ℂ) • tficExtX j)
lemma tficExtHam_def (L : ℕ) [NeZero L] (g : ℝ) : tficExtHam L g =
    - ∑ j : ZMod L, ((g⁻¹ : ℂ) • tficExtZBond j + (g : ℂ) • tficExtX j) := by rfl

section ExtendedTFICCircuit

private lemma tficExtPhysIdx_ne_succ {L a b : ℕ} [NeZero L] (ha : a < L) (hb : b + 1 < L)
    (hne : a ≠ b + 1) :
    tficExtPhysIdx (L := L) (a : ZMod L) ≠ tficExtPhysIdx ((b : ZMod L) + 1) := by
  intro h; apply hne
  rw [show (b : ZMod L) + 1 = ((b + 1 : ℕ) : ZMod L) by push_cast; rfl,
    tficExtPhysIdx_inj, zmod_natCast_eq_iff_lt ha hb] at h
  exact h

/-- Stage 1 of `uTFIC`: $\mathrm{CZ}_{\sigma,0}\,\mathrm{CZ}_{\sigma,-1}\,H_\sigma$. -/
noncomputable def uTficStart (L : ℕ) [NeZero L] :
    unitary (tficExtSpace L →ₗ[ℂ] tficExtSpace L) :=
  czUnitary (tficExtAncIdx L) (tficExtPhysIdx 0) *
    czUnitary (tficExtAncIdx L) (tficExtPhysIdx (-1)) * hadamardUnitary (tficExtAncIdx L)
/-- Stage 2 of `uTFIC`: sitewise Hadamard layer on all physical sites. -/
noncomputable def uTficH (L : ℕ) [NeZero L] :
    unitary (tficExtSpace L →ₗ[ℂ] tficExtSpace L) :=
  hadamardProd (Finset.univ.image (tficExtPhysIdx (L := L)))
/-- Stage 3 of `uTFIC`: $\mathrm{CX}_{k, k+1}$ staircase ($k = 0$ innermost to $m - 1$). -/
noncomputable def uTficStaircaseUp (m L : ℕ) [NeZero L] :
    unitary (tficExtSpace L →ₗ[ℂ] tficExtSpace L) := (List.range m).foldr (fun (k : ℕ) acc ↦
  acc * cxUnitary (tficExtPhysIdx (k : ZMod L)) (tficExtPhysIdx ((k : ZMod L) + 1))) 1
private lemma uTficStaircaseUp_zero (L : ℕ) [NeZero L] : uTficStaircaseUp 0 L = 1 := by
  simp [uTficStaircaseUp]
private lemma uTficStaircaseUp_succ (m L : ℕ) [NeZero L] :
    uTficStaircaseUp (m + 1) L =
      cxUnitary (tficExtPhysIdx (m : ZMod L)) (tficExtPhysIdx ((m : ZMod L) + 1)) *
        uTficStaircaseUp m L := by
  rw [uTficStaircaseUp, List.range_succ, List.foldr_concat, one_mul,
    foldr_mul_unitary (fun k : ℕ ↦ cxUnitary (tficExtPhysIdx (k : ZMod L))
      (tficExtPhysIdx ((k : ZMod L) + 1)))]; rfl
/-- Stage 4 of `uTFIC`: closing $\mathrm{CX}_{-1,\sigma}\,\mathrm{CX}_{\sigma,-1}$ layer. -/
noncomputable def uTficFinish (L : ℕ) [NeZero L] :
    unitary (tficExtSpace L →ₗ[ℂ] tficExtSpace L) :=
  cxUnitary (tficExtPhysIdx (-1)) (tficExtAncIdx L) *
    cxUnitary (tficExtAncIdx L) (tficExtPhysIdx (-1))
/-- Explicit 4-stage Clifford duality unitary $\mathcal{U}_{\mathrm{TFIC}}$ on
`tficExtSpace L`. -/
noncomputable def uTFIC (L : ℕ) [NeZero L] : unitary (tficExtSpace L →ₗ[ℂ] tficExtSpace L) :=
  uTficFinish L * uTficStaircaseUp (L - 1) L * uTficH L * uTficStart L
lemma uTFIC_def (L : ℕ) [NeZero L] :
    uTFIC L = uTficFinish L * uTficStaircaseUp (L - 1) L * uTficH L * uTficStart L := by rfl

variable {L : ℕ} [NeZero L]

private lemma conj_uTficStart (hL : 2 ≤ L) :
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficStart L) (tficAncZ L) =
      tficAncX L * tficExtZ 0 * tficExtZ (-1) ∧
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficStart L) (tficAncX L) =
      tficAncZ L ∧
    (∀ j : ZMod L, Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L)
      (uTficStart L) (tficExtZ j) = tficExtZ j) ∧
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficStart L) (tficExtX 0) =
      tficAncZ L * tficExtX 0 ∧
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficStart L)
      (tficExtX (-1)) = tficAncZ L * tficExtX (-1) ∧
    (∀ j : ZMod L, j ≠ 0 → j ≠ -1 → Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L)
      (uTficStart L) (tficExtX j) = tficExtX j) := by
  have ha0 := tficExtAncIdx_ne_physIdx (0 : ZMod L)
  have ha1 := tficExtAncIdx_ne_physIdx (-1 : ZMod L)
  have h10 : (-1 : ZMod L) ≠ 0 := by
    rw [zmod_neg_one_eq L (by omega), ← Nat.cast_zero, ne_eq,
      zmod_natCast_eq_iff_lt (by omega) (by omega)]; omega
  have h01 : tficExtPhysIdx (0 : ZMod L) ≠ tficExtPhysIdx (-1 : ZMod L) :=
    fun h ↦ h10 (tficExtPhysIdx_inj.mp h).symm
  refine ⟨?_, ?_, fun j ↦ ?_, ?_, ?_, fun j hj0 hj1 ↦ ?_⟩ <;>
    rw [uTficStart, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply]
  · rw [tficAncZ_def, conjStarAlgAut_hadamardUnitary_pauliZOp,
      conjStarAlgAut_czUnitary_pauliXOp_left ha1, map_mul,
      conjStarAlgAut_czUnitary_pauliXOp_left ha0, conjStarAlgAut_czUnitary_pauliZOp,
      ← tficAncX_def, ← tficExtZ_def, ← tficExtZ_def, mul_assoc]
  · rw [tficAncX_def, conjStarAlgAut_hadamardUnitary_pauliXOp,
      conjStarAlgAut_czUnitary_pauliZOp, conjStarAlgAut_czUnitary_pauliZOp, ← tficAncZ_def]
  · rw [tficExtZ_def, conjStarAlgAut_hadamardUnitary_pauliZOp_of_ne (tficExtAncIdx_ne_physIdx j),
      conjStarAlgAut_czUnitary_pauliZOp, conjStarAlgAut_czUnitary_pauliZOp, ← tficExtZ_def]
  · rw [tficExtX_def, conjStarAlgAut_hadamardUnitary_pauliXOp_of_ne ha0,
      conjStarAlgAut_czUnitary_pauliXOp_of_ne (tficExtPhysIdx_ne_ancIdx 0) h01,
      conjStarAlgAut_czUnitary_pauliXOp_right ha0, ← tficAncZ_def, ← tficExtX_def]
  · rw [tficExtX_def, conjStarAlgAut_hadamardUnitary_pauliXOp_of_ne ha1,
      conjStarAlgAut_czUnitary_pauliXOp_right ha1, map_mul, conjStarAlgAut_czUnitary_pauliZOp,
      conjStarAlgAut_czUnitary_pauliXOp_of_ne (tficExtPhysIdx_ne_ancIdx (-1)) h01.symm,
      ← tficAncZ_def, ← tficExtX_def]
  · rw [tficExtX_def, conjStarAlgAut_hadamardUnitary_pauliXOp_of_ne (tficExtAncIdx_ne_physIdx j),
      conjStarAlgAut_czUnitary_pauliXOp_of_ne (tficExtPhysIdx_ne_ancIdx j)
        (by simpa [tficExtPhysIdx_inj] using hj1),
      conjStarAlgAut_czUnitary_pauliXOp_of_ne (tficExtPhysIdx_ne_ancIdx j)
        (by simpa [tficExtPhysIdx_inj] using hj0), ← tficExtX_def]

private lemma conj_uTficH :
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficH L) (tficAncX L) =
      tficAncX L ∧
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficH L) (tficAncZ L) =
      tficAncZ L ∧
    (∀ j : ZMod L, Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficH L)
      (tficExtX j) = tficExtZ j) ∧
    (∀ j : ZMod L, Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficH L)
      (tficExtZ j) = tficExtX j) := by
  have hinter_anc : (Finset.univ.image (tficExtPhysIdx (L := L))) ∩ {tficExtAncIdx L} = ∅ := by
    ext k; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]; rintro ⟨j, _, rfl⟩; exact tficExtPhysIdx_ne_ancIdx j
  have hinter_p : ∀ j : ZMod L, Finset.univ.image (tficExtPhysIdx (L := L)) ∩
      {tficExtPhysIdx j} = {tficExtPhysIdx j} := fun j ↦ by
    ext k; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, and_iff_right_iff_imp]; rintro rfl; exact ⟨j, rfl⟩
  have hbot : ∀ s : Finset (Fin (L + 1)), symmDiff ∅ s = s := fun s ↦ by
    rw [← Finset.bot_eq_empty, bot_symmDiff]
  have hbotr : ∀ s : Finset (Fin (L + 1)), symmDiff s ∅ = s := fun s ↦ by
    rw [← Finset.bot_eq_empty, symmDiff_bot]
  have hsym : ∀ s : Finset (Fin (L + 1)), symmDiff s s = ∅ := fun s ↦ by
    rw [← Finset.bot_eq_empty, symmDiff_self]
  refine ⟨?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;> rw [uTficH]
  · rw [tficAncX_def, ← pauliXProd_singleton, ← mul_one (pauliXProd _), ← pauliZProd_empty,
      conjStarAlgAut_hadamardProd]
    simp_rw [hbotr, hinter_anc, Finset.inter_empty, hbotr]
    simp
  · rw [tficAncZ_def, ← pauliZProd_singleton, ← one_mul (pauliZProd _), ← pauliXProd_empty,
      conjStarAlgAut_hadamardProd]
    simp_rw [hbot, hinter_anc, hbotr, Finset.inter_empty, Finset.empty_inter]
    simp
  · rw [tficExtX_def, ← pauliXProd_singleton, ← mul_one (pauliXProd _), ← pauliZProd_empty,
      conjStarAlgAut_hadamardProd]
    simp_rw [hbotr, hinter_p, hsym, hbot, Finset.inter_empty]
    simp [tficExtZ_def]
  · rw [tficExtZ_def, ← pauliZProd_singleton, ← one_mul (pauliZProd _), ← pauliXProd_empty,
      conjStarAlgAut_hadamardProd]
    simp_rw [hbot, hinter_p, hsym, Finset.inter_empty, Finset.empty_inter]
    simp [tficExtX_def]

private lemma conj_uTficStaircaseUp_anc {m : ℕ} :
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficStaircaseUp m L)
      (tficAncX L) = tficAncX L ∧
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficStaircaseUp m L)
      (tficAncZ L) = tficAncZ L := by
  induction m with
  | zero => rw [uTficStaircaseUp_zero, map_one]; exact ⟨rfl, rfl⟩
  | succ m ih =>
      rw [uTficStaircaseUp_succ, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply, ih.1, ih.2,
        tficAncX_def, tficAncZ_def,
        conjStarAlgAut_cxUnitary_pauliXOp_of_ne (tficExtAncIdx_ne_physIdx _),
        conjStarAlgAut_cxUnitary_pauliZOp_of_ne (tficExtAncIdx_ne_physIdx _)]
      exact ⟨rfl, rfl⟩

private lemma conj_uTficStaircaseUp_X {m i : ℕ} (hm : m ≤ L - 1) (hi : i < L) :
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficStaircaseUp m L)
      (tficExtX (i : ZMod L)) = if i ≤ m then
        pauliXProd ((Finset.Icc i m).image (fun r : ℕ ↦ tficExtPhysIdx (r : ZMod L)))
      else tficExtX (i : ZMod L) := by
  induction m with
  | zero =>
      rw [uTficStaircaseUp_zero, map_one]; split_ifs with h0
      · have hi0 : i = 0 := by omega
        subst hi0; simp [Finset.Icc_self, tficExtX_def]
      · rfl
  | succ m ih =>
      have hne : tficExtPhysIdx (L := L) (m : ZMod L) ≠
          tficExtPhysIdx ((m : ZMod L) + 1) :=
        tficExtPhysIdx_ne_succ (L := L) (a := m) (b := m) (by omega) (by omega) (by omega)
      rw [uTficStaircaseUp_succ, conjStarAlgAut_mul_apply, ih (by omega)]
      by_cases him : i ≤ m
      · simp only [him, ↓reduceIte, show i ≤ m + 1 by omega]
        rw [← mul_one (pauliXProd _), ← pauliZProd_empty, conjStarAlgAut_cxUnitary_pauliWord hne]
        have hc : tficExtPhysIdx (L := L) (m : ZMod L) ∈
            (Finset.Icc i m).image (fun r : ℕ ↦ tficExtPhysIdx (r : ZMod L)) :=
          Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨him, le_rfl⟩)
        simp only [hc, ↓reduceIte, Finset.notMem_empty]
        rw [← Finset.bot_eq_empty, symmDiff_self, Finset.bot_eq_empty, pauliZProd_empty, mul_one]
        congr 1; ext k
        simp only [Finset.mem_symmDiff, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro (⟨⟨r, hr, rfl⟩, _⟩ | ⟨rfl, _⟩)
          · exact ⟨r, ⟨hr.1, by omega⟩, rfl⟩
          · exact ⟨m + 1, ⟨by omega, le_rfl⟩, by push_cast; rfl⟩
        · rintro ⟨r, hr, rfl⟩
          by_cases hrm : r = m + 1
          · subst hrm; right
            refine ⟨by push_cast; rfl, fun ⟨r', hr', he⟩ ↦ ?_⟩
            rw [Nat.cast_add, Nat.cast_one] at he
            exact tficExtPhysIdx_ne_succ (L := L) (a := r') (b := m)
              (by omega) (by omega) (by omega) he
          · left; refine ⟨⟨r, ⟨hr.1, by omega⟩, rfl⟩, ?_⟩
            exact tficExtPhysIdx_ne_succ (L := L) (a := r) (b := m)
              (by omega) (by omega) hrm
      · by_cases him1 : i = m + 1
        · subst him1
          simp only [him, ↓reduceIte, le_refl, Finset.Icc_self, Finset.image_singleton,
            pauliXProd_singleton, Nat.cast_add, Nat.cast_one, tficExtX_def,
            conjStarAlgAut_cxUnitary_pauliXOp_right hne]
        · have hne_ic : tficExtPhysIdx (L := L) (i : ZMod L) ≠ tficExtPhysIdx (m : ZMod L) :=
            fun h ↦ by rw [tficExtPhysIdx_inj, zmod_natCast_eq_iff_lt hi (by omega)] at h; omega
          simp only [him, ↓reduceIte, show ¬ i ≤ m + 1 by omega, tficExtX_def,
            conjStarAlgAut_cxUnitary_pauliXOp_of_ne hne_ic]

private lemma conj_uTficStaircaseUp_Z {m i : ℕ} (hm : m ≤ L - 1) (hi : i < L) :
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficStaircaseUp m L)
      (tficExtZ (i : ZMod L)) = if 1 ≤ i ∧ i ≤ m then
        tficExtZ ((i - 1 : ℕ) : ZMod L) * tficExtZ (i : ZMod L) else tficExtZ (i : ZMod L) := by
  induction m with
  | zero => rw [uTficStaircaseUp_zero, map_one]; split_ifs with h <;> [omega; rfl]
  | succ m ih =>
      have hne : tficExtPhysIdx (L := L) (m : ZMod L) ≠
          tficExtPhysIdx ((m : ZMod L) + 1) :=
        tficExtPhysIdx_ne_succ (a := m) (b := m) (by omega) (by omega) (by omega)
      rw [uTficStaircaseUp_succ, conjStarAlgAut_mul_apply, ih (by omega)]
      by_cases him : 1 ≤ i ∧ i ≤ m
      · have hne1 := tficExtPhysIdx_ne_succ (L := L) (a := i - 1) (b := m)
          (by omega) (by omega) (by omega)
        have hne2 := tficExtPhysIdx_ne_succ (L := L) (a := i) (b := m) hi (by omega) (by omega)
        simp only [him, and_self, ↓reduceIte, show i ≤ m + 1 by omega, map_mul, tficExtZ_def,
          conjStarAlgAut_cxUnitary_pauliZOp_of_ne hne1,
          conjStarAlgAut_cxUnitary_pauliZOp_of_ne hne2]
      · simp only [him, ↓reduceIte]; by_cases him1 : i = m + 1
        · subst him1; simp only [le_add_iff_nonneg_left, zero_le, le_refl, and_self, ↓reduceIte,
            add_tsub_cancel_right, Nat.cast_add, Nat.cast_one, tficExtZ_def,
            conjStarAlgAut_cxUnitary_pauliZOp_right hne]
        · have hne2 := tficExtPhysIdx_ne_succ (L := L) (a := i) (b := m) hi (by omega) him1
          simp only [show ¬ (1 ≤ i ∧ i ≤ m + 1) by omega, ↓reduceIte, tficExtZ_def,
            conjStarAlgAut_cxUnitary_pauliZOp_of_ne hne2]

private lemma conj_uTficFinish :
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficFinish L)
      (tficAncX L) = tficExtX (-1) ∧
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficFinish L)
      (tficExtX (-1)) = tficExtX (-1) * tficAncX L ∧
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficFinish L)
      (tficAncZ L) = tficExtZ (-1) * tficAncZ L ∧
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficFinish L)
      (tficExtZ (-1)) = tficAncZ L ∧
    (∀ j : ZMod L, j ≠ -1 →
      Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficFinish L)
        (tficExtX j) = tficExtX j ∧
      Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficFinish L)
        (tficExtZ j) = tficExtZ j) := by
  have ha1 := tficExtAncIdx_ne_physIdx (-1 : ZMod L)
  have h1a := tficExtPhysIdx_ne_ancIdx (-1 : ZMod L)
  have hXa : tficAncX L * tficAncX L = 1 := by rw [tficAncX_def, pauliX_sq]
  have hZ1 : tficExtZ (-1 : ZMod L) * tficExtZ (-1 : ZMod L) = 1 := by
    rw [tficExtZ_def, pauliZ_sq]
  have cX : Commute (tficAncX L) (tficExtX (-1 : ZMod L)) := by
    rw [tficAncX_def, tficExtX_def]; exact pauliXOp_commute _ _
  have cZ : Commute (tficExtZ (-1 : ZMod L)) (tficAncZ L) := by
    rw [tficExtZ_def, tficAncZ_def]; exact pauliZOp_commute _ _
  refine ⟨?_, ?_, ?_, ?_, fun j hj ↦ ⟨?_, ?_⟩⟩ <;> rw [uTficFinish, conjStarAlgAut_mul_apply]
  · rw [tficAncX_def, conjStarAlgAut_cxUnitary_pauliXOp_left ha1, map_mul,
      conjStarAlgAut_cxUnitary_pauliXOp_right h1a, conjStarAlgAut_cxUnitary_pauliXOp_left h1a,
      ← tficAncX_def, ← tficExtX_def, ← mul_assoc, cX.eq, mul_assoc, hXa, mul_one]
  · rw [tficExtX_def, conjStarAlgAut_cxUnitary_pauliXOp_right ha1,
      conjStarAlgAut_cxUnitary_pauliXOp_left h1a, ← tficExtX_def, ← tficAncX_def]
  · rw [tficAncZ_def, conjStarAlgAut_cxUnitary_pauliZOp_left ha1,
      conjStarAlgAut_cxUnitary_pauliZOp_right h1a, ← tficExtZ_def, ← tficAncZ_def]
  · rw [tficExtZ_def, conjStarAlgAut_cxUnitary_pauliZOp_right ha1, map_mul,
      conjStarAlgAut_cxUnitary_pauliZOp_left h1a, conjStarAlgAut_cxUnitary_pauliZOp_right h1a,
      ← tficAncZ_def, ← tficExtZ_def, cZ.eq, mul_assoc, hZ1, mul_one]
  · have hja := tficExtPhysIdx_ne_ancIdx j; have hj1 : tficExtPhysIdx j ≠ tficExtPhysIdx (-1) :=
      fun h ↦ hj (tficExtPhysIdx_inj.mp h)
    rw [tficExtX_def, conjStarAlgAut_cxUnitary_pauliXOp_of_ne hja,
      conjStarAlgAut_cxUnitary_pauliXOp_of_ne hj1, ← tficExtX_def]
  · have hja := tficExtPhysIdx_ne_ancIdx j; have hj1 : tficExtPhysIdx j ≠ tficExtPhysIdx (-1) :=
      fun h ↦ hj (tficExtPhysIdx_inj.mp h)
    rw [tficExtZ_def, conjStarAlgAut_cxUnitary_pauliZOp_of_ne hj1,
      conjStarAlgAut_cxUnitary_pauliZOp_of_ne hja, ← tficExtZ_def]

omit [NeZero L] in
private lemma map_pauliXProd_fixed (u : unitary (tficExtSpace L →ₗ[ℂ] tficExtSpace L))
    (s : Finset (Fin (L + 1)))
    (hs : ∀ k ∈ s, Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L)
      u (pauliXOp k) = pauliXOp k) :
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) u (pauliXProd s) =
      pauliXProd s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hsym : symmDiff ({a} : Finset (Fin (L + 1))) s = insert a s := by
        ext k; by_cases hk : k = a <;> simp [Finset.mem_symmDiff, hk, ha]
      rw [← hsym, ← pauliXProd_mul, pauliXProd_singleton, map_mul,
        hs a (Finset.mem_insert_self a s), ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)]

private lemma conj_uTficFinish_pauliXProd_of_lt (hL : 2 ≤ L) (a b : ℕ) (hb : b < L - 1) :
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficFinish L)
      (pauliXProd ((Finset.Icc a b).image (fun r : ℕ ↦ tficExtPhysIdx (r : ZMod L)))) =
      pauliXProd ((Finset.Icc a b).image (fun r : ℕ ↦ tficExtPhysIdx (r : ZMod L))) := by
  obtain ⟨_, _, _, _, hFj⟩ := conj_uTficFinish (L := L)
  refine map_pauliXProd_fixed (uTficFinish L) _ fun k hk ↦ ?_
  rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩; rw [Finset.mem_Icc] at hr
  have hr1 : (r : ZMod L) ≠ -1 := fun h ↦ by
    rw [zmod_neg_one_eq L (by omega), zmod_natCast_eq_iff_lt (by omega) (by omega)] at h; omega
  exact (hFj _ hr1).1

private lemma image_Icc_zero_sub_one :
    (Finset.Icc 0 (L - 1)).image (fun r : ℕ ↦ tficExtPhysIdx (L := L) (r : ZMod L)) =
      Finset.univ.image (tficExtPhysIdx (L := L)) := by
  ext k; simp only [Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨r, _, hr⟩ ↦ ⟨_, Finset.mem_univ _, hr⟩, fun ⟨j, _, hj⟩ ↦
    ⟨j.val, ⟨Nat.zero_le _, Nat.le_sub_one_of_lt (ZMod.val_lt j)⟩, by
      rw [ZMod.natCast_zmod_val]; exact hj⟩⟩

private lemma pauliXProd_Icc_split_right (hL : 2 ≤ L) {k : ℕ} (hk : k < L) :
    pauliXProd ((Finset.Icc k (L - 1)).image (fun r : ℕ ↦ tficExtPhysIdx (L := L) (r : ZMod L))) =
      tficExtX (-1) *
        pauliXProd ((Finset.Icc k (L - 2)).image (fun r : ℕ ↦ tficExtPhysIdx (r : ZMod L))) := by
  rw [tficExtX_def, ← pauliXProd_singleton, pauliXProd_mul]; congr 1
  have hnot : tficExtPhysIdx (L := L) (-1 : ZMod L) ∉
      (Finset.Icc k (L - 2)).image (fun r : ℕ ↦ tficExtPhysIdx (L := L) (r : ZMod L)) := by
    simp only [Finset.mem_image, Finset.mem_Icc, zmod_neg_one_eq L (by omega), not_exists, not_and]
    intro r hr he; rw [tficExtPhysIdx_inj, zmod_natCast_eq_iff_lt (by omega) (by omega)] at he
    omega
  ext x; by_cases hx : x = tficExtPhysIdx (L := L) (-1 : ZMod L)
  · subst hx
    have hl : tficExtPhysIdx (L := L) (-1 : ZMod L) ∈ symmDiff
        ({tficExtPhysIdx (L := L) (-1 : ZMod L)} : Finset (Fin (L + 1)))
        ((Finset.Icc k (L - 2)).image (fun r : ℕ ↦ tficExtPhysIdx (L := L) (r : ZMod L))) :=
      Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_singleton_self _, hnot⟩)
    have hr : tficExtPhysIdx (L := L) (-1 : ZMod L) ∈ (Finset.Icc k (L - 1)).image
        (fun r : ℕ ↦ tficExtPhysIdx (L := L) (r : ZMod L)) :=
      Finset.mem_image.mpr ⟨L - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        (zmod_neg_one_eq L (by omega)).symm ▸ rfl⟩
    exact iff_of_true hr hl
  · simp only [Finset.mem_symmDiff, Finset.mem_singleton, hx, false_and, false_or,
      not_false_eq_true, and_true, Finset.mem_image, Finset.mem_Icc]
    refine ⟨fun ⟨r, hr, he⟩ ↦ ⟨r, ⟨hr.1, ?_⟩, he⟩, fun ⟨r, hr, he⟩ ↦ ⟨r, ⟨hr.1, by omega⟩, he⟩⟩
    by_contra hgt; have hrL : r = L - 1 := by omega
    subst hrL
    exact hx (he.symm.trans (congrArg tficExtPhysIdx (zmod_neg_one_eq L (by omega)).symm))

theorem conj_uTFIC_tficAncZ (hL : 2 ≤ L) : Unitary.conjStarAlgAut ℂ
    (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L) (tficAncZ L) = tficExtSymmOp L := by
  obtain ⟨hsZ, _, _, _, _, _⟩ := conj_uTficStart (L := L) hL
  obtain ⟨hHX, _, hHXp, _⟩ := conj_uTficH (L := L)
  obtain ⟨hSa, _⟩ := conj_uTficStaircaseUp_anc (L := L) (m := L - 1)
  obtain ⟨hFX, _, _, _, _⟩ := conj_uTficFinish (L := L)
  have hH1 : Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTficH L)
      (tficAncX L * tficExtZ 0 * tficExtZ (-1)) =
      tficAncX L * (tficExtX 0 * tficExtX (-1)) := by
    rw [map_mul, map_mul, hHX,
      show Unitary.conjStarAlgAut ℂ _ (uTficH L) (tficExtZ 0) = tficExtX 0 from
        (conj_uTficH (L := L)).2.2.2 0,
      show Unitary.conjStarAlgAut ℂ _ (uTficH L) (tficExtZ (-1)) = tficExtX (-1) from
        (conj_uTficH (L := L)).2.2.2 (-1),
      mul_assoc]
  have hX0 := conj_uTficStaircaseUp_X (L := L) (m := L - 1) (i := 0) le_rfl (by omega)
  simp only [Nat.zero_le, ↓reduceIte, Nat.cast_zero] at hX0
  have hXm := conj_uTficStaircaseUp_X (L := L) (m := L - 1) (i := L - 1) le_rfl (by omega)
  simp only [le_refl, ↓reduceIte, Finset.Icc_self, Finset.image_singleton, pauliXProd_singleton,
    ← zmod_neg_one_eq L (by omega), ← tficExtX_def] at hXm
  have hX1 : Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L)
      (uTficStaircaseUp (L - 1) L) (tficExtX 0 * tficExtX (-1)) =
      pauliXProd ((Finset.Icc 0 (L - 2)).image (fun r : ℕ ↦ tficExtPhysIdx (r : ZMod L))) := by
    have hsq : tficExtX (-1 : ZMod L) * tficExtX (-1 : ZMod L) = 1 := by
      rw [tficExtX_def, pauliX_sq]
    have hcm : Commute (tficExtX (-1 : ZMod L)) (pauliXProd ((Finset.Icc 0 (L - 2)).image
        (fun r : ℕ ↦ tficExtPhysIdx (r : ZMod L)))) := by
      rw [tficExtX_def, ← pauliXProd_singleton]; exact pauliXProd_comm _ _
    rw [map_mul, hX0, hXm, pauliXProd_Icc_split_right hL (by omega), mul_assoc, ← hcm.eq,
      ← mul_assoc, hsq, one_mul]
  rw [uTFIC_def, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply,
    hsZ, hH1, map_mul, hSa, hX1, map_mul, hFX, conj_uTficFinish_pauliXProd_of_lt hL 0 (L - 2)
      (by omega),
    ← pauliXProd_Icc_split_right hL (k := 0) (by omega), image_Icc_zero_sub_one, tficExtSymmOp_def]

theorem conj_uTFIC_tficExtZ {k : ℕ} (hk : k < L) (hL : 2 ≤ L) :
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L)
      (tficExtZ (k : ZMod L)) = tficAncX L *
        pauliXProd ((Finset.Icc k (L - 1)).image (fun r : ℕ ↦ tficExtPhysIdx (r : ZMod L))) := by
  obtain ⟨_, _, hsZ, _, _, _⟩ := conj_uTficStart (L := L) hL
  obtain ⟨_, _, _, hHZ⟩ := conj_uTficH (L := L)
  obtain ⟨_, hFXm1, _, _, _⟩ := conj_uTficFinish (L := L)
  have hSX := conj_uTficStaircaseUp_X (L := L) (m := L - 1) (i := k) le_rfl hk
  simp only [show k ≤ L - 1 by omega, ↓reduceIte] at hSX
  rw [uTFIC_def, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply,
    hsZ, hHZ, hSX, pauliXProd_Icc_split_right hL hk, map_mul, hFXm1,
    conj_uTficFinish_pauliXProd_of_lt hL k (L - 2) (by omega),
    tficExtX_def, tficAncX_def, ← pauliXProd_singleton, ← pauliXProd_singleton,
    pauliXProd_mul, pauliXProd_mul, pauliXProd_mul, pauliXProd_mul]
  congr 1; ext q
  by_cases h1 : q = tficExtPhysIdx (L := L) (-1 : ZMod L) <;>
    by_cases h2 : q = tficExtAncIdx L <;>
    by_cases h3 : q ∈ (Finset.Icc k (L - 2)).image
        (fun r : ℕ ↦ tficExtPhysIdx (L := L) (r : ZMod L)) <;>
    simp [Finset.mem_symmDiff, h1, h2, h3]

theorem conj_uTFIC_tficExtZBond (hL : 2 ≤ L) (j : ZMod L) :
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L)
      (tficExtZBond j) = tficExtX j := by
  have hXa : tficAncX L * tficAncX L = 1 := by rw [tficAncX_def, pauliX_sq]
  have hjv := ZMod.val_lt j
  have hcast : (j.val : ZMod L) = j := ZMod.natCast_zmod_val j
  by_cases hj : j = -1
  · subst hj; rw [tficExtZBond_neg_one, map_mul, map_mul, conj_uTFIC_tficAncZ hL]
    have hm1 : Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L)
        (tficExtZ (-1)) = tficAncX L * tficExtX (-1) := by
      have h := conj_uTFIC_tficExtZ (L := L) (k := L - 1) (by omega) hL
      rwa [Finset.Icc_self, Finset.image_singleton, pauliXProd_singleton, ← tficExtX_def,
        ← zmod_neg_one_eq L (by omega)] at h
    have h0 : Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L)
        (tficExtZ 0) = tficAncX L * tficExtSymmOp L := by
      have h := conj_uTFIC_tficExtZ (L := L) (k := 0) (by omega) hL
      rwa [Nat.cast_zero, image_Icc_zero_sub_one, ← tficExtSymmOp_def] at h
    rw [hm1, h0, tficAncX_def, tficExtX_def, tficExtSymmOp_def, ← pauliXProd_singleton,
      ← pauliXProd_singleton, pauliXProd_mul, pauliXProd_mul, pauliXProd_mul, pauliXProd_mul]
    congr 1; ext q
    by_cases h1 : q = tficExtAncIdx L <;>
      by_cases h2 : q = tficExtPhysIdx (L := L) (-1 : ZMod L) <;>
      by_cases h3 : q ∈ Finset.univ.image (tficExtPhysIdx (L := L)) <;>
      simp [Finset.mem_symmDiff, h1, h2, h3]
  · have hjlt : j.val < L - 1 := by
      by_contra hge; have hve : j.val = L - 1 := by omega
      exact hj (by rw [← hcast, hve, zmod_neg_one_eq L (by omega)])
    have hc1 : ((j.val + 1 : ℕ) : ZMod L) = j + 1 := by rw [Nat.cast_add, Nat.cast_one, hcast]
    have hA := conj_uTFIC_tficExtZ hjv hL; rw [hcast] at hA
    have hB := conj_uTFIC_tficExtZ (by omega : j.val + 1 < L) hL; rw [hc1] at hB
    rw [tficExtZBond_of_ne hj, map_mul, hA, hB]
    have hcomm : Commute (tficAncX L)
        (pauliXProd ((Finset.Icc j.val (L - 1)).image (fun r : ℕ ↦ tficExtPhysIdx (L := L)
          (r : ZMod L)))) := by
      rw [tficAncX_def, ← pauliXProd_singleton]; exact pauliXProd_comm _ _
    rw [mul_assoc (tficAncX L), ← mul_assoc _ (tficAncX L), hcomm.symm.eq,
      mul_assoc (tficAncX L), ← mul_assoc (tficAncX L) (tficAncX L), hXa, one_mul, pauliXProd_mul]
    have hsym : symmDiff ((Finset.Icc j.val (L - 1)).image (fun r : ℕ ↦ tficExtPhysIdx (L := L)
        (r : ZMod L))) ((Finset.Icc (j.val + 1) (L - 1)).image
          (fun r : ℕ ↦ tficExtPhysIdx (r : ZMod L))) = {tficExtPhysIdx j} := by
      have hIcc : Finset.Icc j.val (L - 1) = insert j.val (Finset.Icc (j.val + 1) (L - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : tficExtPhysIdx (L := L) j ∉
          (Finset.Icc (j.val + 1) (L - 1)).image (fun r : ℕ ↦ tficExtPhysIdx (L := L)
            (r : ZMod L)) := by
        simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
        intro r hr he; rw [← hcast, tficExtPhysIdx_inj,
          zmod_natCast_eq_iff_lt (by omega) hjv] at he; omega
      rw [hIcc, Finset.image_insert, hcast]
      ext k; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hk : k = tficExtPhysIdx j
      · subst hk; simp only [hnot, not_false_eq_true, and_self, false_and, or_false]
      · simp only [hk, false_or, and_not_self, or_self]
    rw [hsym, pauliXProd_singleton, tficExtX_def]

theorem conj_uTFIC_tficExtX (hL : 2 ≤ L) (j : ZMod L) :
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L) (tficExtX j) =
      tficExtZBond (j - 1) := by
  obtain ⟨_, _, _, hsX0, hsXm1, hsXj⟩ := conj_uTficStart (L := L) hL
  obtain ⟨_, hHZ, hHX, _⟩ := conj_uTficH (L := L)
  obtain ⟨_, hSaZ⟩ := conj_uTficStaircaseUp_anc (L := L) (m := L - 1)
  obtain ⟨_, _, hFaZ, hFZm1, hFj⟩ := conj_uTficFinish (L := L)
  have h10 : (-1 : ZMod L) ≠ 0 := by
    rw [zmod_neg_one_eq L (by omega), ← Nat.cast_zero, ne_eq,
      zmod_natCast_eq_iff_lt (by omega) (by omega)]; omega
  have hZa : tficAncZ L * tficAncZ L = 1 := by rw [tficAncZ_def, pauliZ_sq]
  by_cases hj0 : j = 0
  · subst hj0
    have hSU0 := conj_uTficStaircaseUp_Z (L := L) (m := L - 1) (i := 0) le_rfl (by omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.cast_zero] at hSU0
    rw [uTFIC_def, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply,
      hsX0, map_mul, hHZ, hHX, map_mul, hSaZ, hSU0, map_mul, hFaZ, (hFj 0 h10.symm).2,
      zero_sub, tficExtZBond_neg_one]
  · by_cases hjm1 : j = -1
    · subst hjm1
      have hL2 : ((L - 1 - 1 : ℕ) : ZMod L) = -1 - 1 := by
        rw [show L - 1 - 1 = L - 2 by omega, Nat.cast_sub (by omega), ZMod.natCast_self,
          zero_sub, Nat.cast_ofNat]; ring
      have hL2n : (-1 - 1 : ZMod L) ≠ -1 := fun h ↦
        zmod_one_ne_zero' hL (by linear_combination -h)
      have hSU := conj_uTficStaircaseUp_Z (L := L) (m := L - 1) (i := L - 1) le_rfl (by omega)
      simp only [show 1 ≤ L - 1 ∧ L - 1 ≤ L - 1 from ⟨by omega, le_rfl⟩, and_self, ↓reduceIte,
        ← zmod_neg_one_eq L (by omega), hL2] at hSU
      rw [uTFIC_def, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply,
        hsXm1, map_mul, hHZ, hHX, map_mul, hSaZ, hSU, map_mul, map_mul, hFaZ, hFZm1,
        (hFj _ hL2n).2, tficExtZBond_of_ne hL2n, sub_add_cancel]
      have c1 : Commute (tficAncZ L) (tficExtZ (-1 - 1)) := by
        rw [tficAncZ_def, tficExtZ_def]; exact pauliZOp_commute _ _
      have c2 : Commute (tficExtZ (-1 : ZMod L)) (tficExtZ (-1 - 1)) :=
        tficExtZ_commute _ _
      rw [mul_assoc (tficExtZ (-1 : ZMod L)), ← mul_assoc (tficAncZ L), c1.eq,
        mul_assoc (tficExtZ (-1 - 1)), hZa, mul_one, c2.eq]
    · have hjv := ZMod.val_lt j
      have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero fun h ↦
        hj0 (by rw [← ZMod.natCast_zmod_val j, h, Nat.cast_zero])
      have hjm_cast : ((j.val - 1 : ℕ) : ZMod L) = j - 1 := by
        rw [Nat.cast_sub hj1, Nat.cast_one, ZMod.natCast_zmod_val]
      have hjm_ne : j - 1 ≠ -1 := fun h ↦ hj0 (by linear_combination h)
      have hSU := conj_uTficStaircaseUp_Z (L := L) (m := L - 1) (i := j.val) le_rfl hjv
      simp only [hj1, show j.val ≤ L - 1 by omega, and_self, ↓reduceIte,
        ZMod.natCast_zmod_val, hjm_cast] at hSU
      rw [uTFIC_def, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply,
        hsXj j hj0 hjm1, hHX, hSU, map_mul, (hFj _ hjm_ne).2, (hFj j hjm1).2,
        tficExtZBond_of_ne hjm_ne, sub_add_cancel]

theorem conj_uTFIC_tficExtSymmOp (hL : 2 ≤ L) : Unitary.conjStarAlgAut ℂ
    (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L) (tficExtSymmOp L) = tficAncZ L := by
  classical
  have hcomm : (↑(Finset.univ : Finset (ZMod L)) : Set (ZMod L)).Pairwise
      (Function.onFun Commute fun j : ZMod L ↦ tficExtZBond (j - 1)) :=
    fun _ _ _ _ _ ↦ tficExtZBond_commute _ _
  have hmap := Finset.map_noncommProd Finset.univ (tficExtX (L := L))
    (fun _ _ _ _ _ ↦ tficExtX_commute _ _)
    (Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L))
  have hcommX : (↑(Finset.univ : Finset (ZMod L)) : Set (ZMod L)).Pairwise
      (Function.onFun Commute fun j : ZMod L ↦
        Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L) (tficExtX j)) :=
    fun _ _ _ _ _ ↦ (tficExtX_commute _ _).map _
  have hcongr : Finset.univ.noncommProd (fun j : ZMod L ↦
        Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L) (tficExtX j))
        hcommX =
      Finset.univ.noncommProd (fun j : ZMod L ↦ tficExtZBond (j - 1)) hcomm :=
    Finset.noncommProd_congr rfl (fun j _ ↦ conj_uTFIC_tficExtX hL j) hcommX
  have hrec : ∀ (S : Finset (ZMod L)) (hS : (↑S : Set (ZMod L)).Pairwise
        (Function.onFun Commute fun j ↦ tficExtZBond (j - 1))) (ψ : tficExtSpace L)
      (x : Fin (L + 1) → Bool), (S.noncommProd (fun j ↦ tficExtZBond (j - 1)) hS ψ).ofLp x =
        (∏ j ∈ S, ((bitSpin (x (tficExtPhysIdx (j - 1))) : ℂ) *
          (if j - 1 = -1 then (bitSpin (x (tficExtAncIdx L)) : ℂ) else 1) *
          bitSpin (x (tficExtPhysIdx j)))) * ψ.ofLp x := by
    intro S hS ψ x; induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
        rw [Finset.noncommProd_insert_of_notMem S a _ hS ha, mul_apply_eq_comp, tficExtZBond_def]
        split_ifs with h
        · rw [mul_apply_eq_comp, mul_apply_eq_comp, tficExtZ_def, tficAncZ_def, tficExtZ_def,
            pauliZOp_apply, pauliZOp_apply, pauliZOp_apply, ih, Finset.prod_insert ha,
            sub_add_cancel]
          simp only [h, ↓reduceIte]; ring
        · rw [mul_apply_eq_comp, tficExtZ_def, tficExtZ_def, pauliZOp_apply, pauliZOp_apply, ih,
            Finset.prod_insert ha, sub_add_cancel]
          simp only [h, ↓reduceIte, mul_one]; ring
  rw [tficExtSymmOp_eq_noncommProd, hmap, hcongr]
  ext ψ x
  refine (hrec Finset.univ hcomm ψ x).trans ?_
  change _ = (pauliZOp (tficExtAncIdx L) ψ).ofLp x; rw [pauliZOp_apply]
  congr 1; simp_rw [Finset.prod_mul_distrib]
  have hp : (∏ j : ZMod L, (bitSpin (x (tficExtPhysIdx (j - 1))) : ℂ)) *
      (∏ j : ZMod L, (bitSpin (x (tficExtPhysIdx j)) : ℂ)) = 1 := by
    rw [Fintype.prod_equiv (Equiv.subRight (1 : ZMod L))
      (fun j : ZMod L ↦ (bitSpin (x (tficExtPhysIdx (j - 1))) : ℂ))
      (fun j : ZMod L ↦ (bitSpin (x (tficExtPhysIdx j)) : ℂ)) (fun _ ↦ rfl),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ by
      rw [← Complex.ofReal_mul, bitSpin_mul_self, Complex.ofReal_one]
  have ha : (∏ j : ZMod L,
      (if j - 1 = (-1 : ZMod L) then (bitSpin (x (tficExtAncIdx L)) : ℂ) else 1)) =
      bitSpin (x (tficExtAncIdx L)) := by
    have hcongr' : ∀ j : ZMod L,
        (if j - 1 = (-1 : ZMod L) then (bitSpin (x (tficExtAncIdx L)) : ℂ) else 1) =
        if j = 0 then (bitSpin (x (tficExtAncIdx L)) : ℂ) else 1 := fun j ↦ by
      by_cases hj : j = 0
      · simp [hj]
      · have hne : j - 1 ≠ (-1 : ZMod L) := fun h ↦ hj (by linear_combination h)
        simp [hj, hne]
    simp_rw [hcongr']; simp [Finset.prod_ite_eq']
  calc (∏ j : ZMod L, (bitSpin (x (tficExtPhysIdx (j - 1))) : ℂ)) *
        (∏ j : ZMod L,
          (if j - 1 = (-1 : ZMod L) then (bitSpin (x (tficExtAncIdx L)) : ℂ) else 1)) *
        (∏ j : ZMod L, (bitSpin (x (tficExtPhysIdx j)) : ℂ))
      = (∏ j : ZMod L,
          (if j - 1 = (-1 : ZMod L) then (bitSpin (x (tficExtAncIdx L)) : ℂ) else 1)) *
        ((∏ j : ZMod L, (bitSpin (x (tficExtPhysIdx (j - 1))) : ℂ)) *
          (∏ j : ZMod L, (bitSpin (x (tficExtPhysIdx j)) : ℂ))) := by ring
    _ = bitSpin (x (tficExtAncIdx L)) := by rw [hp, mul_one, ha]

theorem conj_uTFIC_sq_tficAncZ (hL : 2 ≤ L) : Unitary.conjStarAlgAut ℂ
    (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L * uTFIC L) (tficAncZ L) = tficAncZ L := by
  rw [conjStarAlgAut_mul_apply, conj_uTFIC_tficAncZ hL, conj_uTFIC_tficExtSymmOp hL]

theorem conj_uTFIC_sq_tficExtSymmOp (hL : 2 ≤ L) : Unitary.conjStarAlgAut ℂ
    (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L * uTFIC L) (tficExtSymmOp L) =
      tficExtSymmOp L := by
  rw [conjStarAlgAut_mul_apply, conj_uTFIC_tficExtSymmOp hL, conj_uTFIC_tficAncZ hL]

theorem conj_uTFIC_star_tficExtX (hL : 2 ≤ L) (j : ZMod L) :
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (star (uTFIC L)) (tficExtX j) =
      tficExtZBond j := by
  conv_lhs => rw [← conj_uTFIC_tficExtZBond hL j]
  exact conjStarAlgAut_star_conj (uTFIC L) (tficExtZBond j)

theorem conj_uTFIC_tficExtHam (hL : 2 ≤ L) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L) (tficExtHam L g) =
      tficExtHam L g⁻¹ := by
  rw [tficExtHam_def, tficExtHam_def, map_neg]
  simp only [Finset.sum_add_distrib, map_add, map_sum, map_smul, conj_uTFIC_tficExtZBond hL,
    conj_uTFIC_tficExtX hL, Complex.ofReal_inv, inv_inv]
  congr 1; rw [add_comm (∑ j : ZMod L, (g⁻¹ : ℂ) • tficExtX j)]; congr 1
  exact Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _
    (fun j ↦ (g : ℂ) • tficExtZBond j) (fun _ ↦ rfl)

end ExtendedTFICCircuit

section ExtendedTFICNSO

/-- Ancilla $|0\rangle$-projector $\widehat P_+ = \frac{1 + \sigma^z}{2}$ (`NEW-PRL.tex` L249). -/
def projPlusTFIC (L : ℕ) : tficExtSpace L →ₗ[ℂ] tficExtSpace L :=
  pauliZPlusProjector (tficExtAncIdx L)
lemma projPlusTFIC_def (L : ℕ) : projPlusTFIC L = pauliZPlusProjector (tficExtAncIdx L) := by rfl
lemma projPlusTFIC_eq_half_one_add (L : ℕ) :
    projPlusTFIC L = (1 / 2 : ℂ) • (1 + tficAncZ L) := by
  rw [projPlusTFIC_def, pauliZPlusProjector_eq_half_one_add, tficAncZ_def]
lemma isStarProjection_projPlusTFIC (L : ℕ) : IsStarProjection (projPlusTFIC L) :=
  isStarProjection_pauliZPlusProjector _
lemma projPlusTFIC_mul_self (L : ℕ) : projPlusTFIC L * projPlusTFIC L = projPlusTFIC L :=
  pauliZPlusProjector_comp_self _
/-- Global physical $\mathbb{Z}_2$ symmetry projector $\widehat P_\eta = \frac{1 + \eta}{2}$. -/
noncomputable def projSymmTFIC (L : ℕ) [NeZero L] : tficExtSpace L →ₗ[ℂ] tficExtSpace L :=
  (1 / 2 : ℂ) • (1 + tficExtSymmOp L)
lemma projSymmTFIC_def (L : ℕ) [NeZero L] :
    projSymmTFIC L = (1 / 2 : ℂ) • (1 + tficExtSymmOp L) := by rfl
lemma isStarProjection_projSymmTFIC (L : ℕ) [NeZero L] : IsStarProjection (projSymmTFIC L) := by
  rw [LinearMap.isStarProjection_iff_isSymmetricProjection, LinearMap.isSymmetricProjection_iff]
  refine ⟨?_, ?_⟩
  · change projSymmTFIC L * projSymmTFIC L = projSymmTFIC L
    rw [projSymmTFIC_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, add_mul,
      mul_add, mul_add, one_mul, mul_one, tficExtSymmOp_mul_self]
    norm_num; ext ψ x; simp only [LinearMap.smul_apply, LinearMap.add_apply, PiLp.smul_apply,
      PiLp.add_apply, one_apply_eq_self, smul_eq_mul]; ring
  · rw [projSymmTFIC_def]; intro ψ φ
    have hX : (tficExtSymmOp L).IsSymmetric := fun a b ↦ by
      rw [tficExtSymmOp_def]; simp only [PiLp.inner_apply, RCLike.inner_apply, pauliXProd_apply]
      exact Finset.sum_equiv (flipSet_involutive
        (Finset.univ.image (tficExtPhysIdx (L := L)))).toPerm
        (fun _ ↦ by simp) fun _ _ ↦ by simp
    simp only [LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, hX ψ φ, map_div₀, map_one, map_ofNat]
lemma projSymmTFIC_mul_self (L : ℕ) [NeZero L] :
    projSymmTFIC L * projSymmTFIC L = projSymmTFIC L :=
  (isStarProjection_projSymmTFIC L).isIdempotentElem
lemma conj_uTFIC_projPlusTFIC {L : ℕ} [NeZero L] (hL : 2 ≤ L) : Unitary.conjStarAlgAut ℂ
    (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L) (projPlusTFIC L) = projSymmTFIC L := by
  rw [projPlusTFIC_eq_half_one_add, map_smul, map_add, map_one, conj_uTFIC_tficAncZ hL,
    projSymmTFIC_def]
lemma conj_uTFIC_projSymmTFIC {L : ℕ} [NeZero L] (hL : 2 ≤ L) : Unitary.conjStarAlgAut ℂ
    (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L) (projSymmTFIC L) = projPlusTFIC L := by
  rw [projSymmTFIC_def, map_smul, map_add, map_one, conj_uTFIC_tficExtSymmOp hL,
    ← projPlusTFIC_eq_half_one_add]
theorem conj_uTFIC_sq_projPlusTFIC {L : ℕ} [NeZero L] (hL : 2 ≤ L) : Unitary.conjStarAlgAut ℂ
    (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L * uTFIC L) (projPlusTFIC L) =
      projPlusTFIC L := by
  rw [conjStarAlgAut_mul_apply, conj_uTFIC_projPlusTFIC hL, conj_uTFIC_projSymmTFIC hL]
theorem conj_uTFIC_sq_projSymmTFIC {L : ℕ} [NeZero L] (hL : 2 ≤ L) : Unitary.conjStarAlgAut ℂ
    (tficExtSpace L →ₗ[ℂ] tficExtSpace L) (uTFIC L * uTFIC L) (projSymmTFIC L) =
      projSymmTFIC L := by
  rw [conjStarAlgAut_mul_apply, conj_uTFIC_projSymmTFIC hL, conj_uTFIC_projPlusTFIC hL]

private lemma commute_half_one_add_left {H : Type*} [Ring H] [Module ℂ H]
    [IsScalarTower ℂ H H] [SMulCommClass ℂ H H] {A B : H} (h : Commute A B) :
    Commute ((1 / 2 : ℂ) • (1 + A)) B :=
  ((Commute.one_left B).add_left h).smul_left (1 / 2 : ℂ)

private lemma commute_projPlusTFIC_tficExtZBond {L : ℕ} [NeZero L] (j : ZMod L) :
    Commute (projPlusTFIC L) (tficExtZBond j) := by
  have hc : Commute (tficAncZ L) (tficExtZBond j) := by
    rw [tficAncZ_def, tficExtZBond_def]
    split_ifs <;> rw [tficExtZ_def, tficExtZ_def]
    · exact ((pauliZOp_commute _ _).mul_right (pauliZOp_commute _ _)).mul_right
        (pauliZOp_commute _ _)
    · exact (pauliZOp_commute _ _).mul_right (pauliZOp_commute _ _)
  rw [projPlusTFIC_eq_half_one_add]; exact commute_half_one_add_left hc

private lemma commute_projPlusTFIC_tficExtX {L : ℕ} [NeZero L] (j : ZMod L) :
    Commute (projPlusTFIC L) (tficExtX j) := by
  rw [projPlusTFIC_eq_half_one_add, tficAncZ_def, tficExtX_def]
  exact commute_half_one_add_left (pauliZ_comm_pauliX_of_ne (tficExtAncIdx_ne_physIdx j))

lemma commute_projPlusTFIC_tficExtHam {L : ℕ} [NeZero L] (g : ℝ) :
    Commute (projPlusTFIC L) (tficExtHam L g) := by
  rw [tficExtHam_def]; refine Commute.neg_right (Commute.sum_right Finset.univ _ _ fun j _ ↦ ?_)
  exact Commute.add_right ((commute_projPlusTFIC_tficExtZBond j).smul_right _)
    ((commute_projPlusTFIC_tficExtX j).smul_right _)

/-- Non-invertible symmetry operator $\widehat D_{\mathrm{TFIC}} = \mathcal{U}_{\mathrm{TFIC}}
\widehat P_+$ (`NEW-PRL.tex` L249). -/
noncomputable def hatDTFIC (L : ℕ) [NeZero L] : tficExtSpace L →ₗ[ℂ] tficExtSpace L :=
  (uTFIC L : tficExtSpace L →ₗ[ℂ] tficExtSpace L) * projPlusTFIC L
lemma hatDTFIC_def (L : ℕ) [NeZero L] :
    hatDTFIC L = (uTFIC L : tficExtSpace L →ₗ[ℂ] tficExtSpace L) * projPlusTFIC L := by rfl
theorem star_hatDTFIC_mul_hatDTFIC (L : ℕ) [NeZero L] :
    star (hatDTFIC L) * hatDTFIC L = projPlusTFIC L := by
  rw [hatDTFIC_def, star_mul, (isStarProjection_projPlusTFIC L).isSelfAdjoint.star_eq,
    mul_assoc, ← mul_assoc (star _), Unitary.coe_star_mul_self, one_mul, projPlusTFIC_mul_self]
theorem hatDTFIC_intertwines_tficExtHam {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ℝ) :
    hatDTFIC L * tficExtHam L g = tficExtHam L g⁻¹ * hatDTFIC L := by
  have hconj := congr_arg (· * (uTFIC L : tficExtSpace L →ₗ[ℂ] tficExtSpace L))
    (conj_uTFIC_tficExtHam hL g)
  rw [Unitary.conjStarAlgAut_apply, mul_assoc, Unitary.coe_star_mul_self, mul_one] at hconj
  rw [hatDTFIC_def, mul_assoc, (commute_projPlusTFIC_tficExtHam g).eq, ← mul_assoc, hconj,
    mul_assoc]
/-- Fully projected duality constant of motion $D = \widehat P_+ \widehat D$ (`NEW-PRL.tex` L250).
-/
noncomputable def projDTFIC (L : ℕ) [NeZero L] : tficExtSpace L →ₗ[ℂ] tficExtSpace L :=
  projPlusTFIC L * hatDTFIC L
lemma projDTFIC_def (L : ℕ) [NeZero L] : projDTFIC L = projPlusTFIC L * hatDTFIC L := by rfl
theorem projDTFIC_intertwines_tficExtHam {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ℝ) :
    projDTFIC L * tficExtHam L g = tficExtHam L g⁻¹ * projDTFIC L := by
  rw [projDTFIC_def, mul_assoc, hatDTFIC_intertwines_tficExtHam hL, ← mul_assoc,
    (commute_projPlusTFIC_tficExtHam g⁻¹).eq, mul_assoc]
theorem projDTFIC_comm_tficExtHam_selfDual {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    Commute (projDTFIC L) (tficExtHam L 1) := by
  rw [Commute, SemiconjBy]; simpa [inv_one] using projDTFIC_intertwines_tficExtHam hL 1
theorem star_projDTFIC_mul_projDTFIC {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    star (projDTFIC L) * projDTFIC L = projSymmTFIC L * projPlusTFIC L := by
  have hstar : ((star (uTFIC L) : unitary _) : tficExtSpace L →ₗ[ℂ] tficExtSpace L) *
      projPlusTFIC L * (uTFIC L : tficExtSpace L →ₗ[ℂ] tficExtSpace L) = projSymmTFIC L := by
    have h1 := conj_uTFIC_projSymmTFIC hL
    have h2 := congr_arg (Unitary.conjStarAlgAut ℂ _ (star (uTFIC L))) h1
    rw [conjStarAlgAut_star_conj] at h2; simpa [Unitary.conjStarAlgAut_apply] using h2.symm
  have hcomm : Commute (projPlusTFIC L) (projSymmTFIC L) := by
    rw [projPlusTFIC_eq_half_one_add, projSymmTFIC_def]
    exact commute_half_one_add (by
      rw [tficAncZ_def, tficExtSymmOp_def, Commute, SemiconjBy, ← pauliZProd_singleton,
        pauliZProd_mul_pauliXProd_of_disjoint (by
          ext k; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro ⟨j, _, rfl⟩; exact tficExtPhysIdx_ne_ancIdx j)])
  rw [projDTFIC_def, hatDTFIC_def, ← mul_assoc, star_mul, star_mul, ← Unitary.coe_star,
    (isStarProjection_projPlusTFIC L).isSelfAdjoint.star_eq]
  calc projPlusTFIC L * ((star (uTFIC L) : unitary _) : tficExtSpace L →ₗ[ℂ] tficExtSpace L) *
        projPlusTFIC L * (projPlusTFIC L * (uTFIC L : _) * projPlusTFIC L)
      = projPlusTFIC L * (((star (uTFIC L) : unitary _) : _) *
          (projPlusTFIC L * projPlusTFIC L) * (uTFIC L : _)) * projPlusTFIC L := by
          simp only [mul_assoc]
    _ = projPlusTFIC L * projSymmTFIC L * projPlusTFIC L := by rw [projPlusTFIC_mul_self, hstar]
    _ = projSymmTFIC L * (projPlusTFIC L * projPlusTFIC L) := by rw [hcomm.eq, mul_assoc]
    _ = projSymmTFIC L * projPlusTFIC L := by rw [projPlusTFIC_mul_self]
theorem projDTFIC_norm_failure_witness (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ∃ ψ : tficExtSpace L, ψ ≠ 0 ∧ projPlusTFIC L ψ = ψ ∧
      ‖hatDTFIC L ψ‖ = ‖ψ‖ ∧ projDTFIC L ψ = 0 := by
  let ψ : tficExtSpace L := (1 - tficExtSymmOp L) (ket (fun _ ↦ false))
  have hne : ψ ≠ 0 := fun h ↦ by
    have hv := congr_arg (fun v : tficExtSpace L ↦ v.ofLp (fun _ ↦ false)) h
    have hf : (fun _ : Fin (L + 1) ↦ false) ≠
        flipSet (Finset.univ.image (tficExtPhysIdx (L := L))) (fun _ ↦ false) := fun he ↦ by
      have h0 := congr_fun he (tficExtPhysIdx (0 : ZMod L))
      simp [Finset.mem_image_of_mem _ (Finset.mem_univ (0 : ZMod L))] at h0
    simp only [ψ, LinearMap.sub_apply, one_apply_eq_self, PiLp.sub_apply, tficExtSymmOp_def,
      pauliXProd_ket, ket_apply, hf, ↓reduceIte, sub_zero, PiLp.zero_apply] at hv
    norm_num at hv
  have hP : projPlusTFIC L ψ = ψ := by
    ext x; simp only [projPlusTFIC_def, pauliZPlusProjector_apply, ψ, LinearMap.sub_apply,
      one_apply_eq_self, PiLp.sub_apply, tficExtSymmOp_def, pauliXProd_ket, ket_apply]
    by_cases hx : x (tficExtAncIdx L)
    · have ha1 : (fun _ : Fin (L + 1) ↦ false) ≠ x := fun h ↦ by
        have := congr_fun h (tficExtAncIdx L); simp [hx] at this
      have ha2 : flipSet (Finset.univ.image (tficExtPhysIdx (L := L))) (fun _ ↦ false) ≠ x :=
        fun h ↦ by have := congr_fun h (tficExtAncIdx L); simp [hx] at this
      simp [hx, ha1.symm, ha2.symm]
    · simp [hx]
  have hS : projSymmTFIC L ψ = 0 := by
    have hmul : (1 + tficExtSymmOp L) * (1 - tficExtSymmOp L) = 0 := by
      calc (1 + tficExtSymmOp L) * (1 - tficExtSymmOp L)
          = 1 - tficExtSymmOp L * tficExtSymmOp L := by noncomm_ring
        _ = 0 := by rw [tficExtSymmOp_mul_self, sub_self]
    rw [projSymmTFIC_def, LinearMap.smul_apply, ← mul_apply_eq_comp, hmul, LinearMap.zero_apply,
      smul_zero]
  have hn1 : ‖hatDTFIC L ψ‖ = ‖ψ‖ := by
    have h1 : ⟪hatDTFIC L ψ, hatDTFIC L ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← LinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
        star_hatDTFIC_mul_hatDTFIC, hP]
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (hatDTFIC L ψ), norm_eq_sqrt_re_inner (𝕜 := ℂ) ψ, h1]
  have hz : projDTFIC L ψ = 0 := by
    have h0 : ⟪projDTFIC L ψ, projDTFIC L ψ⟫_ℂ = 0 := by
      rw [← LinearMap.adjoint_inner_right, ← LinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
        star_projDTFIC_mul_projDTFIC hL, mul_apply_eq_comp, hP, hS, inner_zero_right]
    rw [← norm_eq_zero, norm_eq_sqrt_re_inner (𝕜 := ℂ), h0]; simp
  exact ⟨ψ, hne, hP, hn1, hz⟩

end ExtendedTFICNSO

end ExtendedTFIC

end Papers.arxiv_2512_21436

