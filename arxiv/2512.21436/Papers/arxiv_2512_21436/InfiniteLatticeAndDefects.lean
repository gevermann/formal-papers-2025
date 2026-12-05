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

public import Papers.arxiv_2512_21436.InfinitePauli
public import Papers.arxiv_2512_21436.LpCliffordCalculus
public import Papers.arxiv_2512_21436.Defs

/-!
# Infinite-Lattice $\mathbb{Z}^2$ Defects, Immobility No-Go Theorems, and Fusion

Formalizes the infinite-lattice $\mathbb{Z}^2$ Xu--Moore operator framework (`z2Space`),
$\eta$-defect and single-fracton defect Hamiltonians and creation operators (Eq. `eq.eta-hor` and
Eq. `eq.fracton`), the periodic boundary 4-corner membrane contrast on `physSpace`, local mobility
along a row/column, boundary-product invariants yielding sharp immobility no-go theorems for
box-supported unitaries and finite-support Pauli unitaries, and algebraic defect fusion rules.
-/

public section

open QuantumInformation
open scoped InnerProductSpace

namespace Papers.arxiv_2512_21436

/-- Infinite square-lattice qubit Hilbert space on $\mathbb{Z}^2$. -/
noncomputable abbrev z2Space := lpQubitSpace (ℤ × ℤ)

local instance instContinuousAddZ2Space : ContinuousAdd z2Space :=
  IsTopologicalAddGroup.toContinuousAdd

section InfiniteLatticeOperators

/-- Single-site Pauli-$X_q$ operator on `z2Space`. -/
noncomputable def z2X (q : ℤ × ℤ) : z2Space →L[ℂ] z2Space := lpPauliXOp q

/-- Single-site Pauli-$Z_q$ operator on `z2Space`. -/
noncomputable def z2Z (q : ℤ × ℤ) : z2Space →L[ℂ] z2Space := lpPauliZOp q

lemma z2X_def (q : ℤ × ℤ) : z2X q = lpPauliXOp q := by rfl
lemma z2Z_def (q : ℤ × ℤ) : z2Z q = lpPauliZOp q := by rfl

/-- Four vertex coordinates of plaquette `q` on $\mathbb{Z}^2$. -/
def z2PlaqSupport (q : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {q, q + (1, 0), q + (0, 1), q + (1, 1)}

lemma z2PlaqSupport_def (q : ℤ × ℤ) :
    z2PlaqSupport q = {q, q + (1, 0), q + (0, 1), q + (1, 1)} := by rfl

@[simp] lemma mem_z2PlaqSupport {q p : ℤ × ℤ} :
    p ∈ z2PlaqSupport q ↔ p = q ∨ p = q + (1, 0) ∨ p = q + (0, 1) ∨ p = q + (1, 1) := by
  simp [z2PlaqSupport_def]

private lemma z2PlaqSupport_eq_product (x y : ℤ) :
    z2PlaqSupport (x, y) = ({x, x + 1} : Finset ℤ) ×ˢ ({y, y + 1} : Finset ℤ) := by
  ext ⟨a, b⟩; simp [mem_z2PlaqSupport, Prod.ext_iff]; tauto

/-- Bare plaquette operator $B_q = Z_q Z_{q+\hat x} Z_{q+\hat y} Z_{q+\hat x+\hat y}$ on
`z2Space`. -/
noncomputable def z2BarePlaquette (q : ℤ × ℤ) : z2Space →L[ℂ] z2Space :=
  lpPauliZProdOp (z2PlaqSupport q)

lemma z2BarePlaquette_def (q : ℤ × ℤ) :
    z2BarePlaquette q = lpPauliZProdOp (z2PlaqSupport q) := by rfl

@[simp] lemma z2BarePlaquette_mul_self (q : ℤ × ℤ) :
    z2BarePlaquette q * z2BarePlaquette q = 1 :=
  lpPauliZProdOp_mul_self (z2PlaqSupport q)

lemma z2BarePlaquette_comm (q₁ q₂ : ℤ × ℤ) :
    Commute (z2BarePlaquette q₁) (z2BarePlaquette q₂) :=
  lpPauliZProdOp_comm (z2PlaqSupport q₁) (z2PlaqSupport q₂)

/-- Local truncated Xu--Moore Hamiltonian with plaquette sign profile `s` on `lpWindow R`^2,
following the overall minus sign convention of Eq. (1) (`eq.XM`) in `NEW-PRL.tex`. -/
noncomputable def z2SignedHam (s : ℤ × ℤ → ℂ) (R : ℕ) (g : ℝ) : z2Space →L[ℂ] z2Space :=
  - ∑ q ∈ lpWindow R ×ˢ lpWindow R, ((s q * (g⁻¹ : ℂ)) • z2BarePlaquette q + (g : ℂ) • z2X q)

lemma z2SignedHam_def (s : ℤ × ℤ → ℂ) (R : ℕ) (g : ℝ) :
    z2SignedHam s R g =
      - ∑ q ∈ lpWindow R ×ˢ lpWindow R,
        ((s q * (g⁻¹ : ℂ)) • z2BarePlaquette q + (g : ℂ) • z2X q) := by rfl

/-- Defect-free local truncated Xu--Moore Hamiltonian $H_{\sf XM}[g]$ on `z2Space`. -/
noncomputable def z2LocalHam (R : ℕ) (g : ℝ) : z2Space →L[ℂ] z2Space :=
  z2SignedHam (fun _ ↦ 1) R g

lemma z2LocalHam_def (R : ℕ) (g : ℝ) : z2LocalHam R g = z2SignedHam (fun _ ↦ 1) R g := by rfl

/-- Horizontal $\eta$-defect sign profile flipping plaquettes `(i, j - 1)` and `(i, j)`. -/
def z2EtaRowSign (i j : ℤ) (q : ℤ × ℤ) : ℂ :=
  if q = (i, j - 1) ∨ q = (i, j) then -1 else 1

/-- Vertical $\eta$-defect sign profile flipping plaquettes `(i - 1, j)` and `(i, j)`. -/
def z2EtaColSign (i j : ℤ) (q : ℤ × ℤ) : ℂ :=
  if q = (i - 1, j) ∨ q = (i, j) then -1 else 1

/-- Single-fracton defect sign profile flipping plaquette `(i, j)`. -/
def z2FractonSign (i j : ℤ) (q : ℤ × ℤ) : ℂ :=
  if q = (i, j) then -1 else 1

lemma z2EtaRowSign_def (i j : ℤ) (q : ℤ × ℤ) :
    z2EtaRowSign i j q = if q = (i, j - 1) ∨ q = (i, j) then -1 else 1 := by rfl

lemma z2EtaColSign_def (i j : ℤ) (q : ℤ × ℤ) :
    z2EtaColSign i j q = if q = (i - 1, j) ∨ q = (i, j) then -1 else 1 := by rfl

lemma z2FractonSign_def (i j : ℤ) (q : ℤ × ℤ) :
    z2FractonSign i j q = if q = (i, j) then -1 else 1 := by rfl

/-- Horizontal $\eta$-defect Hamiltonian $H^{\mathrm{row}}_{(\bar i, j)}$ on `z2Space`
(Eq. `eq.eta-hor`, flipping plaquettes `(i, j - 1)` and `(i, j)` with Eq. (1) signs). -/
noncomputable def z2EtaRowDefectHam (i j : ℤ) (R : ℕ) (g : ℝ) : z2Space →L[ℂ] z2Space :=
  z2SignedHam (z2EtaRowSign i j) R g

/-- Vertical $\eta$-defect Hamiltonian $H^{\mathrm{col}}_{(i, \bar j)}$ on `z2Space`
(flipping plaquettes `(i - 1, j)` and `(i, j)`). -/
noncomputable def z2EtaColDefectHam (i j : ℤ) (R : ℕ) (g : ℝ) : z2Space →L[ℂ] z2Space :=
  z2SignedHam (z2EtaColSign i j) R g

/-- Single-fracton defect Hamiltonian on `z2Space` (Eq. `eq.fracton`, flipping `(i, j)`). -/
noncomputable def z2FractonDefectHam (i j : ℤ) (R : ℕ) (g : ℝ) : z2Space →L[ℂ] z2Space :=
  z2SignedHam (z2FractonSign i j) R g

lemma z2EtaRowDefectHam_def (i j : ℤ) (R : ℕ) (g : ℝ) :
    z2EtaRowDefectHam i j R g = z2SignedHam (z2EtaRowSign i j) R g := by rfl

lemma z2EtaColDefectHam_def (i j : ℤ) (R : ℕ) (g : ℝ) :
    z2EtaColDefectHam i j R g = z2SignedHam (z2EtaColSign i j) R g := by rfl

lemma z2FractonDefectHam_def (i j : ℤ) (R : ℕ) (g : ℝ) :
    z2FractonDefectHam i j R g = z2SignedHam (z2FractonSign i j) R g := by rfl

end InfiniteLatticeOperators

section DefectOperatorsAndPbcContrast

/-- Infinite horizontal subsystem symmetry line $\hat\eta^{\mathrm{row}}_j = \prod_k X_{k, j}$. -/
noncomputable def z2EtaRowLine (j : ℤ) : unitary (z2Space →L[ℂ] z2Space) :=
  lpPauliXSetUnitary {q : ℤ × ℤ | q.2 = j}

/-- Infinite vertical subsystem symmetry line $\hat\eta^{\mathrm{col}}_i = \prod_l X_{i, l}$. -/
noncomputable def z2EtaColLine (i : ℤ) : unitary (z2Space →L[ℂ] z2Space) :=
  lpPauliXSetUnitary {q : ℤ × ℤ | q.1 = i}

/-- Horizontal half-infinite defect string $\widehat\eta^{\mathrm{row}}_{\bar i, j} =
\prod_{k > i} X_{k, j}$ (Eq. L644). -/
noncomputable def z2EtaRowHalfString (i j : ℤ) : unitary (z2Space →L[ℂ] z2Space) :=
  lpPauliXSetUnitary {q : ℤ × ℤ | i < q.1 ∧ q.2 = j}

/-- Vertical half-infinite defect string $\widehat\eta^{\mathrm{col}}_{i, \bar j} =
\prod_{l > j} X_{i, l}$. -/
noncomputable def z2EtaColHalfString (i j : ℤ) : unitary (z2Space →L[ℂ] z2Space) :=
  lpPauliXSetUnitary {q : ℤ × ℤ | q.1 = i ∧ j < q.2}

/-- Quarter-plane fracton membrane $\widehat f_{i, j} = \prod_{k > i} \prod_{l > j} X_{k, l}$
(Eq. `eq.fracton` L659). -/
noncomputable def z2FractonMembrane (i j : ℤ) : unitary (z2Space →L[ℂ] z2Space) :=
  lpPauliXSetUnitary {q : ℤ × ℤ | i < q.1 ∧ j < q.2}

lemma z2EtaRowLine_def (j : ℤ) :
    z2EtaRowLine j = lpPauliXSetUnitary {q : ℤ × ℤ | q.2 = j} := by rfl
lemma z2EtaColLine_def (i : ℤ) :
    z2EtaColLine i = lpPauliXSetUnitary {q : ℤ × ℤ | q.1 = i} := by rfl
lemma z2EtaRowHalfString_def (i j : ℤ) :
    z2EtaRowHalfString i j = lpPauliXSetUnitary {q : ℤ × ℤ | i < q.1 ∧ q.2 = j} := by rfl
lemma z2EtaColHalfString_def (i j : ℤ) :
    z2EtaColHalfString i j = lpPauliXSetUnitary {q : ℤ × ℤ | q.1 = i ∧ j < q.2} := by rfl
lemma z2FractonMembrane_def (i j : ℤ) :
    z2FractonMembrane i j = lpPauliXSetUnitary {q : ℤ × ℤ | i < q.1 ∧ j < q.2} := by rfl

private lemma conjStarAlgAut_lpPauliXSetUnitary_z2X (S : Set (ℤ × ℤ)) (q : ℤ × ℤ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) (lpPauliXSetUnitary S) (z2X q) = z2X q := by
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_lpPauliXSetUnitary,
    coe_lpPauliXSetUnitary, z2X_def, ← coe_lpPauliXUnitary, lpPauliXUnitary_def,
    coe_lpPauliXSetUnitary, lpPauliXSetOp_comm, mul_assoc, lpPauliXSetOp_mul_self, mul_one]

private lemma conjStarAlgAut_lpPauliXSetUnitary_z2SignedHam (S : Set (ℤ × ℤ))
    (s₁ s₂ : ℤ × ℤ → ℂ) (R : ℕ) (g : ℝ)
    (hs : ∀ q, Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (lpPauliXSetUnitary S) (z2BarePlaquette q) = s₂ q • z2BarePlaquette q) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) (lpPauliXSetUnitary S)
      (z2SignedHam s₁ R g) = z2SignedHam (fun q ↦ s₁ q * s₂ q) R g := by
  rw [z2SignedHam_def, z2SignedHam_def, map_neg, map_sum]; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_add, map_smul, map_smul, hs q, conjStarAlgAut_lpPauliXSetUnitary_z2X, smul_smul]
  ring_nf

private lemma ncard_filter_coe_finset {α : Type*} (A : Finset α) (P : α → Prop)
    [DecidablePred P] : ((↑A : Set α) ∩ {x | P x}).ncard = (A.filter P).card := by
  rw [← Set.ncard_coe_finset, Finset.coe_filter]; rfl

private lemma odd_card_pair_gt (a i : ℤ) :
    Odd (({a, a + 1} : Finset ℤ).filter (fun k ↦ i < k)).card ↔ a = i := by
  by_cases ha : a = i
  · subst ha; rw [show ({a, a + 1} : Finset ℤ).filter (fun k ↦ a < k) = {a + 1} by
      ext k; simp; omega, Finset.card_singleton]; simp
  · by_cases hlt : i < a
    · rw [show ({a, a + 1} : Finset ℤ).filter (fun k ↦ i < k) = {a, a + 1} by
        ext k; simp; omega, Finset.card_pair (by omega)]; simp [ha]
    · rw [show ({a, a + 1} : Finset ℤ).filter (fun k ↦ i < k) = ∅ by
        ext k; simp; omega, Finset.card_empty]; simp [ha]

private lemma odd_card_pair_eq (a j : ℤ) :
    Odd (({a, a + 1} : Finset ℤ).filter (fun l ↦ l = j)).card ↔ a = j - 1 ∨ a = j := by
  by_cases h1 : a = j
  · subst h1; rw [show ({a, a + 1} : Finset ℤ).filter (fun l ↦ l = a) = {a} by
      ext l; simp; omega, Finset.card_singleton]; simp
  · by_cases h2 : a = j - 1
    · rw [show ({a, a + 1} : Finset ℤ).filter (fun l ↦ l = j) = {a + 1} by
        ext l; simp; omega, Finset.card_singleton]; simp [h2]
    · rw [show ({a, a + 1} : Finset ℤ).filter (fun l ↦ l = j) = ∅ by
        ext l; simp; omega, Finset.card_empty]; simp [h1, h2]

theorem conjStarAlgAut_z2EtaRowLine_z2BarePlaquette (j : ℤ) (q : ℤ × ℤ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) (z2EtaRowLine j) (z2BarePlaquette q) =
      z2BarePlaquette q := by
  rcases q with ⟨x, y⟩
  rw [z2EtaRowLine_def, z2BarePlaquette_def, conjStarAlgAut_lpPauliXSetUnitary_lpPauliZProd,
    ncard_filter_coe_finset]
  have hf : (z2PlaqSupport (x, y)).filter (fun p : ℤ × ℤ ↦ p.2 = j) =
      ({x, x + 1} : Finset ℤ) ×ˢ (({y, y + 1} : Finset ℤ).filter (fun l ↦ l = j)) := by
    rw [z2PlaqSupport_eq_product]; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  have hxy : ({x, x + 1} : Finset ℤ).card = 2 := Finset.card_pair (by omega)
  have heven : Even ((z2PlaqSupport (x, y)).filter (fun p : ℤ × ℤ ↦ p.2 = j)).card := by
    rw [hf, Finset.card_product, hxy]; exact (by decide : Even 2).mul_right _
  rw [heven.neg_one_pow, one_smul]

theorem conjStarAlgAut_z2EtaColLine_z2BarePlaquette (i : ℤ) (q : ℤ × ℤ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) (z2EtaColLine i) (z2BarePlaquette q) =
      z2BarePlaquette q := by
  rcases q with ⟨x, y⟩
  rw [z2EtaColLine_def, z2BarePlaquette_def, conjStarAlgAut_lpPauliXSetUnitary_lpPauliZProd,
    ncard_filter_coe_finset]
  have hf : (z2PlaqSupport (x, y)).filter (fun p : ℤ × ℤ ↦ p.1 = i) =
      (({x, x + 1} : Finset ℤ).filter (fun k ↦ k = i)) ×ˢ ({y, y + 1} : Finset ℤ) := by
    rw [z2PlaqSupport_eq_product]; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  have hxy : ({y, y + 1} : Finset ℤ).card = 2 := Finset.card_pair (by omega)
  have heven : Even ((z2PlaqSupport (x, y)).filter (fun p : ℤ × ℤ ↦ p.1 = i)).card := by
    rw [hf, Finset.card_product, hxy]; exact (by decide : Even 2).mul_left _
  rw [heven.neg_one_pow, one_smul]

theorem conjStarAlgAut_z2EtaRowHalfString_z2BarePlaquette (i j : ℤ) (q : ℤ × ℤ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2EtaRowHalfString i j) (z2BarePlaquette q) = z2EtaRowSign i j q • z2BarePlaquette q := by
  rcases q with ⟨x, y⟩
  rw [z2EtaRowHalfString_def, z2BarePlaquette_def, conjStarAlgAut_lpPauliXSetUnitary_lpPauliZProd,
    ncard_filter_coe_finset, z2EtaRowSign_def]
  have hf : (z2PlaqSupport (x, y)).filter (fun p : ℤ × ℤ ↦ i < p.1 ∧ p.2 = j) =
      (({x, x + 1} : Finset ℤ).filter (fun k ↦ i < k)) ×ˢ
        (({y, y + 1} : Finset ℤ).filter (fun l ↦ l = j)) := by
    rw [z2PlaqSupport_eq_product]; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  simp only [hf, neg_one_pow_eq_ite, ← Nat.not_odd_iff_even, ite_not, Finset.card_product,
    Nat.odd_mul, odd_card_pair_gt, odd_card_pair_eq, Prod.ext_iff]
  have hiff : (x = i ∧ (y = j - 1 ∨ y = j)) ↔ (x = i ∧ y = j - 1 ∨ x = i ∧ y = j) := by tauto
  simp only [hiff]

theorem conjStarAlgAut_z2EtaColHalfString_z2BarePlaquette (i j : ℤ) (q : ℤ × ℤ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2EtaColHalfString i j) (z2BarePlaquette q) = z2EtaColSign i j q • z2BarePlaquette q := by
  rcases q with ⟨x, y⟩
  rw [z2EtaColHalfString_def, z2BarePlaquette_def, conjStarAlgAut_lpPauliXSetUnitary_lpPauliZProd,
    ncard_filter_coe_finset, z2EtaColSign_def]
  have hf : (z2PlaqSupport (x, y)).filter (fun p : ℤ × ℤ ↦ p.1 = i ∧ j < p.2) =
      (({x, x + 1} : Finset ℤ).filter (fun k ↦ k = i)) ×ˢ
        (({y, y + 1} : Finset ℤ).filter (fun l ↦ j < l)) := by
    rw [z2PlaqSupport_eq_product]; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  simp only [hf, neg_one_pow_eq_ite, ← Nat.not_odd_iff_even, ite_not, Finset.card_product,
    Nat.odd_mul, odd_card_pair_eq, odd_card_pair_gt, Prod.ext_iff]
  have hiff : ((x = i - 1 ∨ x = i) ∧ y = j) ↔ (x = i - 1 ∧ y = j ∨ x = i ∧ y = j) := by tauto
  simp only [hiff]

theorem conjStarAlgAut_z2FractonMembrane_z2BarePlaquette (i j : ℤ) (q : ℤ × ℤ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2FractonMembrane i j) (z2BarePlaquette q) = z2FractonSign i j q • z2BarePlaquette q := by
  rcases q with ⟨x, y⟩
  rw [z2FractonMembrane_def, z2BarePlaquette_def, conjStarAlgAut_lpPauliXSetUnitary_lpPauliZProd,
    ncard_filter_coe_finset, z2FractonSign_def]
  have hf : (z2PlaqSupport (x, y)).filter (fun p : ℤ × ℤ ↦ i < p.1 ∧ j < p.2) =
      (({x, x + 1} : Finset ℤ).filter (fun k ↦ i < k)) ×ˢ
        (({y, y + 1} : Finset ℤ).filter (fun l ↦ j < l)) := by
    rw [z2PlaqSupport_eq_product]; ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product]; tauto
  simp only [hf, neg_one_pow_eq_ite, ← Nat.not_odd_iff_even, ite_not, Finset.card_product,
    Nat.odd_mul, odd_card_pair_gt, Prod.ext_iff]

/-- Horizontal line symmetry $\hat\eta^{\mathrm{row}}_j$ preserves `z2LocalHam R g`. -/
theorem conjStarAlgAut_z2EtaRowLine_z2LocalHam (j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) (z2EtaRowLine j) (z2LocalHam R g) =
      z2LocalHam R g := by
  rw [z2LocalHam_def, z2EtaRowLine_def]
  exact (conjStarAlgAut_lpPauliXSetUnitary_z2SignedHam _ _ (fun _ ↦ 1) R g fun q ↦ by
    rw [← z2EtaRowLine_def, conjStarAlgAut_z2EtaRowLine_z2BarePlaquette, one_smul]).trans (by simp)

/-- Vertical line symmetry $\hat\eta^{\mathrm{col}}_i$ preserves `z2LocalHam R g`. -/
theorem conjStarAlgAut_z2EtaColLine_z2LocalHam (i : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) (z2EtaColLine i) (z2LocalHam R g) =
      z2LocalHam R g := by
  rw [z2LocalHam_def, z2EtaColLine_def]
  exact (conjStarAlgAut_lpPauliXSetUnitary_z2SignedHam _ _ (fun _ ↦ 1) R g fun q ↦ by
    rw [← z2EtaColLine_def, conjStarAlgAut_z2EtaColLine_z2BarePlaquette, one_smul]).trans (by simp)

/-- Horizontal half-string $\widehat\eta^{\mathrm{row}}_{\bar i, j}$ maps `z2LocalHam R g` to
`z2EtaRowDefectHam i j R g` (L646). -/
theorem conjStarAlgAut_z2EtaRowHalfString_z2LocalHam (i j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2EtaRowHalfString i j) (z2LocalHam R g) = z2EtaRowDefectHam i j R g := by
  rw [z2LocalHam_def, z2EtaRowHalfString_def, z2EtaRowDefectHam_def]
  exact (conjStarAlgAut_lpPauliXSetUnitary_z2SignedHam _ _ (z2EtaRowSign i j) R g fun q ↦ by
    rw [← z2EtaRowHalfString_def, conjStarAlgAut_z2EtaRowHalfString_z2BarePlaquette]).trans
    (by simp)

/-- Vertical half-string $\widehat\eta^{\mathrm{col}}_{i, \bar j}$ maps `z2LocalHam R g` to
`z2EtaColDefectHam i j R g`. -/
theorem conjStarAlgAut_z2EtaColHalfString_z2LocalHam (i j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2EtaColHalfString i j) (z2LocalHam R g) = z2EtaColDefectHam i j R g := by
  rw [z2LocalHam_def, z2EtaColHalfString_def, z2EtaColDefectHam_def]
  exact (conjStarAlgAut_lpPauliXSetUnitary_z2SignedHam _ _ (z2EtaColSign i j) R g fun q ↦ by
    rw [← z2EtaColHalfString_def, conjStarAlgAut_z2EtaColHalfString_z2BarePlaquette]).trans
    (by simp)

/-- Fracton membrane $\widehat f_{i, j}$ maps `z2LocalHam R g` to `z2FractonDefectHam i j R g`
(L652--661). -/
theorem conjStarAlgAut_z2FractonMembrane_z2LocalHam (i j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2FractonMembrane i j) (z2LocalHam R g) = z2FractonDefectHam i j R g := by
  rw [z2LocalHam_def, z2FractonMembrane_def, z2FractonDefectHam_def]
  exact (conjStarAlgAut_lpPauliXSetUnitary_z2SignedHam _ _ (z2FractonSign i j) R g fun q ↦ by
    rw [← z2FractonMembrane_def, conjStarAlgAut_z2FractonMembrane_z2BarePlaquette]).trans
    (by simp)

/-- Rectangular membrane operator $\prod_{k \in (i, a],\, l \in (j, b]} X_{k, l}$ on the finite
periodic torus `physSpace Lx Ly` (L664). -/
def torusFractonMembraneOp (Lx Ly i a j b : ℕ) [NeZero Lx] [NeZero Ly] :
    physSpace Lx Ly →ₗ[ℂ] physSpace Lx Ly :=
  pauliXProd ((Finset.Ioc i a ×ˢ Finset.Ioc j b).image
    (fun p : ℕ × ℕ ↦ bareIdx (((p.1 : ZMod Lx), (p.2 : ZMod Ly)) : TorusSite Lx Ly)))

lemma torusFractonMembraneOp_def (Lx Ly i a j b : ℕ) [NeZero Lx] [NeZero Ly] :
    torusFractonMembraneOp Lx Ly i a j b =
      pauliXProd ((Finset.Ioc i a ×ˢ Finset.Ioc j b).image
        (fun p : ℕ × ℕ ↦ bareIdx (((p.1 : ZMod Lx), (p.2 : ZMod Ly)) : TorusSite Lx Ly))) := by
  rfl

@[simp] lemma torusFractonMembraneOp_mul_self (Lx Ly i a j b : ℕ) [NeZero Lx] [NeZero Ly] :
    torusFractonMembraneOp Lx Ly i a j b * torusFractonMembraneOp Lx Ly i a j b = 1 :=
  pauliXProd_mul_self _

private lemma odd_card_zmod_Ioc_inter_pair {L i a : ℕ} (hL : 2 ≤ L) (hia : i < a) (ha : a < L)
    (x : ZMod L) :
    Odd (((Finset.Ioc i a).image (Nat.cast : ℕ → ZMod L)) ∩ {x, x + 1}).card ↔
      x = (i : ZMod L) ∨ x = (a : ZMod L) := by
  have : NeZero L := ⟨by omega⟩
  let S : Finset (ZMod L) := (Finset.Ioc i a).image (Nat.cast : ℕ → ZMod L)
  have hmem : ∀ z : ZMod L, z ∈ S ↔ i < z.val ∧ z.val ≤ a := fun z ↦ by
    simp only [S, Finset.mem_image, Finset.mem_Ioc]
    refine ⟨fun ⟨k, ⟨hk1, hk2⟩, hkz⟩ ↦ ?_,
      fun ⟨hz1, hz2⟩ ↦ ⟨z.val, ⟨hz1, hz2⟩, ZMod.natCast_zmod_val z⟩⟩
    rw [← hkz, ZMod.val_natCast_of_lt (by omega)]; exact ⟨hk1, hk2⟩
  have hxne : x ≠ x + 1 := fun h ↦ by
    have h0 : (1 : ZMod L) = 0 := by linear_combination -h
    have hv := congr_arg ZMod.val h0
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega
  have hx1_val : (x + 1).val = if x.val + 1 < L then x.val + 1 else 0 := by
    have hlt := ZMod.val_lt x
    rw [ZMod.val_add, ZMod.val_one'' (by omega)]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show x.val + 1 = L by omega, Nat.mod_self]
  have hxi : x = (i : ZMod L) ↔ x.val = i :=
    ⟨fun h ↦ by rw [h, ZMod.val_natCast_of_lt (by omega)],
     fun h ↦ by rw [← ZMod.natCast_zmod_val x, h]⟩
  have hxa : x = (a : ZMod L) ↔ x.val = a :=
    ⟨fun h ↦ by rw [h, ZMod.val_natCast_of_lt (by omega)],
     fun h ↦ by rw [← ZMod.natCast_zmod_val x, h]⟩
  rw [hxi, hxa]
  by_cases h1 : x ∈ S <;> by_cases h2 : x + 1 ∈ S
  · rw [show S ∩ {x, x + 1} = {x, x + 1} by ext z; simp [h1, h2],
      Finset.card_pair hxne]
    rw [hmem] at h1 h2; simp only [hx1_val] at h2
    split_ifs at h2 <;> [exact iff_of_false (by decide) (by omega); exact absurd h2.1 (by omega)]
  · rw [show S ∩ {x, x + 1} = {x} by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hz, h⟩ ↦ h.elim id (fun h' ↦ absurd (h' ▸ hz) h2), fun h ↦ ⟨h ▸ h1, Or.inl h⟩⟩,
      Finset.card_singleton]
    rw [hmem] at h1 h2; simp only [hx1_val] at h2
    split_ifs at h2 <;> [exact iff_of_true (by decide) (Or.inr (by omega));
      exact iff_of_true (by decide) (Or.inr (by omega))]
  · rw [show S ∩ {x, x + 1} = {x + 1} by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hz, h⟩ ↦ h.elim (fun h' ↦ absurd (h' ▸ hz) h1) id, fun h ↦ ⟨h ▸ h2, Or.inr h⟩⟩,
      Finset.card_singleton]
    rw [hmem] at h1 h2; simp only [hx1_val] at h2
    split_ifs at h2 <;>
      [exact iff_of_true (by decide) (Or.inl (by omega)); exact absurd h2.1 (by omega)]
  · rw [show S ∩ {x, x + 1} = ∅ by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨hz, rfl | rfl⟩ <;> [exact h1 hz; exact h2 hz], Finset.card_empty]
    rw [hmem] at h1 h2; simp only [hx1_val] at h2
    split_ifs at h2 <;> [exact iff_of_false (by decide) (by omega);
      exact iff_of_false (by decide) (by omega)]

/-- On a periodic torus (`physSpace Lx Ly`, $L_x, L_y \ge 2$), conjugating `barePlaquette q` by the
strict rectangular membrane `torusFractonMembraneOp` flips all four corner plaquettes
`(i, j), (a, j), (i, b), (a, b)` rather than a single plaquette (L664). -/
theorem torusFractonMembraneOp_conj_barePlaquette {Lx Ly i a j b : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hi : i < a) (ha : a < Lx) (hj : j < b) (hb : b < Ly)
    (q : TorusSite Lx Ly) :
    torusFractonMembraneOp Lx Ly i a j b * barePlaquette q *
        torusFractonMembraneOp Lx Ly i a j b =
      (if (q = ((i : ZMod Lx), (j : ZMod Ly)) ∨ q = ((a : ZMod Lx), (j : ZMod Ly)) ∨
          q = ((i : ZMod Lx), (b : ZMod Ly)) ∨ q = ((a : ZMod Lx), (b : ZMod Ly)))
        then (-1 : ℂ) else 1) • barePlaquette q := by
  let S : Finset (TorusSite Lx Ly) :=
    (Finset.Ioc i a ×ˢ Finset.Ioc j b).image (fun p : ℕ × ℕ ↦ ((p.1 : ZMod Lx), (p.2 : ZMod Ly)))
  have hsx : (Finset.Ioc i a ×ˢ Finset.Ioc j b).image
      (fun p : ℕ × ℕ ↦ bareIdx (((p.1 : ZMod Lx), (p.2 : ZMod Ly)) : TorusSite Lx Ly)) =
      S.image bareIdx := by rw [Finset.image_image]; rfl
  rw [torusFractonMembraneOp_def, hsx, barePlaquette_def, pauliXProd_mul_pauliZProd_comm,
    Algebra.smul_mul_assoc, mul_assoc, pauliXProd_mul_self, mul_one,
    ← Finset.image_inter _ _ (bareIdx_injective Lx Ly),
    Finset.card_image_of_injective _ (bareIdx_injective Lx Ly)]
  simp only [neg_one_pow_eq_ite, ← Nat.not_odd_iff_even, ite_not]
  have hS : S = ((Finset.Ioc i a).image (Nat.cast : ℕ → ZMod Lx)) ×ˢ
      ((Finset.Ioc j b).image (Nat.cast : ℕ → ZMod Ly)) := by
    ext ⟨u, v⟩; simp only [S, Finset.mem_image, Finset.mem_product, Finset.mem_Ioc, Prod.ext_iff]
    exact ⟨fun ⟨⟨p₁, p₂⟩, ⟨hp1, hp2⟩, hu, hv⟩ ↦ ⟨⟨p₁, hp1, hu⟩, ⟨p₂, hp2, hv⟩⟩,
      fun ⟨⟨p₁, hp1, hu⟩, ⟨p₂, hp2, hv⟩⟩ ↦ ⟨(p₁, p₂), ⟨hp1, hp2⟩, hu, hv⟩⟩
  have hP : plaquetteCorners q = ({q.1, q.1 + 1} : Finset (ZMod Lx)) ×ˢ
      ({q.2, q.2 + 1} : Finset (ZMod Ly)) := by
    ext ⟨u, v⟩; simp [mem_plaquetteCorners, Prod.ext_iff]; tauto
  simp only [hS, hP, Finset.product_inter_product, Finset.card_product, Nat.odd_mul,
    odd_card_zmod_Ioc_inter_pair hLx hi ha, odd_card_zmod_Ioc_inter_pair hLy hj hb, Prod.ext_iff]
  have hiff : ((q.1 = ↑i ∨ q.1 = ↑a) ∧ (q.2 = ↑j ∨ q.2 = ↑b)) ↔
      (q.1 = ↑i ∧ q.2 = ↑j ∨ q.1 = ↑a ∧ q.2 = ↑j ∨
        q.1 = ↑i ∧ q.2 = ↑b ∨ q.1 = ↑a ∧ q.2 = ↑b) := by tauto
  simp only [hiff]

/-- Torus 4-corner membrane conjugation of `xuMooreHam` (L664 contrast). -/
theorem torusFractonMembraneOp_conj_xuMooreHam {Lx Ly i a j b : ℕ} [NeZero Lx] [NeZero Ly]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hi : i < a) (ha : a < Lx) (hj : j < b) (hb : b < Ly)
    (g : ℝ) :
    torusFractonMembraneOp Lx Ly i a j b * xuMooreHam (Lx := Lx) (Ly := Ly) g *
        torusFractonMembraneOp Lx Ly i a j b =
      - ∑ q : TorusSite Lx Ly,
        ((((if (q = ((i : ZMod Lx), (j : ZMod Ly)) ∨ q = ((a : ZMod Lx), (j : ZMod Ly)) ∨
            q = ((i : ZMod Lx), (b : ZMod Ly)) ∨ q = ((a : ZMod Lx), (b : ZMod Ly)))
          then (-1 : ℂ) else 1) * (g⁻¹ : ℂ)) • barePlaquette q) + (g : ℂ) • physX q) := by
  rw [xuMooreHam_def, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    torusFractonMembraneOp_conj_barePlaquette hLx hLy hi ha hj hb q, smul_smul, mul_comm (g⁻¹ : ℂ)]
  congr 1
  rw [torusFractonMembraneOp_def, physX_def, ← pauliXProd_singleton, pauliXProd_comm, mul_assoc,
    pauliXProd_mul_self, mul_one]

end DefectOperatorsAndPbcContrast

section MobilityAndLocalityObstructions

private lemma lpConj_mul (u v : unitary (z2Space →L[ℂ] z2Space)) (x : z2Space →L[ℂ] z2Space) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) (u * v) x =
      Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) u
        (Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) v x) := by
  rw [map_mul]; rfl

private lemma conjStarAlgAut_lpPauliXUnitary_z2BarePlaquette (p q : ℤ × ℤ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) (lpPauliXUnitary p) (z2BarePlaquette q) =
      (if p ∈ z2PlaqSupport q then (-1 : ℂ) else 1) • z2BarePlaquette q := by
  rw [lpPauliXUnitary_def, z2BarePlaquette_def, conjStarAlgAut_lpPauliXSetUnitary_lpPauliZProd]
  by_cases hp : p ∈ z2PlaqSupport q
  · simp [hp]
  · rw [Set.inter_singleton_eq_empty.mpr hp]; simp [hp]

/-- Local $X_{(i + 1, j)}$ moves the horizontal $\eta$-defect along its row (L648). -/
theorem conjStarAlgAut_lpPauliXUnitary_z2EtaRowDefectHam (i j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (lpPauliXUnitary (i + 1, j)) (z2EtaRowDefectHam i j R g) =
      z2EtaRowDefectHam (i + 1) j R g := by
  rw [z2EtaRowDefectHam_def, z2EtaRowDefectHam_def, lpPauliXUnitary_def]
  refine (conjStarAlgAut_lpPauliXSetUnitary_z2SignedHam _ _ _ R g fun q ↦ by
    rw [← lpPauliXUnitary_def]
    exact conjStarAlgAut_lpPauliXUnitary_z2BarePlaquette (i + 1, j) q).trans ?_
  refine congrArg (fun s ↦ z2SignedHam s R g) ?_; ext ⟨x, y⟩
  have hm : (i + 1, j) ∈ z2PlaqSupport (x, y) ↔
      (x = i ∨ x = i + 1) ∧ (y = j - 1 ∨ y = j) := by
    simp only [mem_z2PlaqSupport, Prod.ext_iff, Prod.mk_add_mk, add_zero]; omega
  simp only [hm, z2EtaRowSign_def, Prod.ext_iff]
  split_ifs <;> first | (norm_num; done) | omega

/-- Local $X_{(i, j + 1)}$ moves the vertical $\eta$-defect along its column (L648). -/
theorem conjStarAlgAut_lpPauliXUnitary_z2EtaColDefectHam (i j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (lpPauliXUnitary (i, j + 1)) (z2EtaColDefectHam i j R g) =
      z2EtaColDefectHam i (j + 1) R g := by
  rw [z2EtaColDefectHam_def, z2EtaColDefectHam_def, lpPauliXUnitary_def]
  refine (conjStarAlgAut_lpPauliXSetUnitary_z2SignedHam _ _ _ R g fun q ↦ by
    rw [← lpPauliXUnitary_def]
    exact conjStarAlgAut_lpPauliXUnitary_z2BarePlaquette (i, j + 1) q).trans ?_
  refine congrArg (fun s ↦ z2SignedHam s R g) ?_; ext ⟨x, y⟩
  have hm : (i, j + 1) ∈ z2PlaqSupport (x, y) ↔
      (x = i - 1 ∨ x = i) ∧ (y = j ∨ y = j + 1) := by
    simp only [mem_z2PlaqSupport, Prod.ext_iff, Prod.mk_add_mk, add_zero]; omega
  simp only [hm, z2EtaColSign_def, Prod.ext_iff]
  split_ifs <;> first | (norm_num; done) | omega

/-- Unitary `U` supported inside the finite box `lpWindow M ×ˢ lpWindow M`: it commutes with
every single-site `z2X q` and `z2Z q` operator outside the box. -/
def z2BoxSupported (M : ℕ) (U : unitary (z2Space →L[ℂ] z2Space)) : Prop :=
  ∀ q ∉ lpWindow M ×ˢ lpWindow M,
    Commute (U : z2Space →L[ℂ] z2Space) (z2X q) ∧ Commute (U : z2Space →L[ℂ] z2Space) (z2Z q)

lemma z2BoxSupported_def (M : ℕ) (U : unitary (z2Space →L[ℂ] z2Space)) :
    z2BoxSupported M U ↔ ∀ q ∉ lpWindow M ×ˢ lpWindow M,
      Commute (U : z2Space →L[ℂ] z2Space) (z2X q) ∧
        Commute (U : z2Space →L[ℂ] z2Space) (z2Z q) := by rfl

/-- Horizontal plaquette boundary product $\prod_{k = -(M+1)}^{M+1} B_{(k, l)}$ across `M`. -/
noncomputable def rowPlaqBoundaryProd (M : ℕ) (l : ℤ) : z2Space →L[ℂ] z2Space :=
  (lpWindow (M + 1)).noncommProd (fun k ↦ z2BarePlaquette (k, l))
    (fun k₁ _ k₂ _ _ ↦ z2BarePlaquette_comm (k₁, l) (k₂, l))

/-- Vertical plaquette boundary product $\prod_{l = -(M+1)}^{M+1} B_{(k, l)}$ across `M`. -/
noncomputable def colPlaqBoundaryProd (M : ℕ) (k : ℤ) : z2Space →L[ℂ] z2Space :=
  (lpWindow (M + 1)).noncommProd (fun l ↦ z2BarePlaquette (k, l))
    (fun l₁ _ l₂ _ _ ↦ z2BarePlaquette_comm (k, l₁) (k, l₂))

lemma rowPlaqBoundaryProd_def (M : ℕ) (l : ℤ) :
    rowPlaqBoundaryProd M l = (lpWindow (M + 1)).noncommProd (fun k ↦ z2BarePlaquette (k, l))
      (fun k₁ _ k₂ _ _ ↦ z2BarePlaquette_comm (k₁, l) (k₂, l)) := by rfl

lemma colPlaqBoundaryProd_def (M : ℕ) (k : ℤ) :
    colPlaqBoundaryProd M k = (lpWindow (M + 1)).noncommProd (fun l ↦ z2BarePlaquette (k, l))
      (fun l₁ _ l₂ _ _ ↦ z2BarePlaquette_comm (k, l₁) (k, l₂)) := by rfl

private lemma prod_Icc_z2BarePlaquette_row (a l : ℤ) (n : ℕ) :
    (Finset.Icc a (a + (n : ℤ))).noncommProd (fun k ↦ z2BarePlaquette (k, l))
        (fun k₁ _ k₂ _ _ ↦ z2BarePlaquette_comm (k₁, l) (k₂, l)) =
      lpPauliZProdOp {(a, l), (a, l + 1), (a + (n : ℤ) + 1, l), (a + (n : ℤ) + 1, l + 1)} := by
  induction n with
  | zero =>
      simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.noncommProd_singleton,
        z2BarePlaquette_def]
      congr 1; ext ⟨x, y⟩; simp [mem_z2PlaqSupport, Prod.ext_iff]; tauto
  | succ n ih =>
      have hIcc : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ)) =
          insert (a + (n : ℤ) + 1) (Finset.Icc a (a + (n : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hcong : (Finset.Icc a (a + ((n + 1 : ℕ) : ℤ))).noncommProd
            (fun k ↦ z2BarePlaquette (k, l))
            (fun k₁ _ k₂ _ _ ↦ z2BarePlaquette_comm (k₁, l) (k₂, l)) =
          (insert (a + (n : ℤ) + 1) (Finset.Icc a (a + (n : ℤ)))).noncommProd
            (fun k ↦ z2BarePlaquette (k, l))
            (fun k₁ _ k₂ _ _ ↦ z2BarePlaquette_comm (k₁, l) (k₂, l)) :=
        Finset.noncommProd_congr hIcc (fun _ _ ↦ rfl) _
      refine hcong.trans ((Finset.noncommProd_insert_of_notMem _ _ _ _
        (by simp only [Finset.mem_Icc]; omega)).trans ?_)
      refine (congrArg (z2BarePlaquette (a + (n : ℤ) + 1, l) * ·) ih).trans ?_
      rw [z2BarePlaquette_def, lpPauliZProdOp_mul]
      congr 1; ext ⟨x, y⟩
      simp only [Finset.mem_symmDiff, mem_z2PlaqSupport, Finset.mem_insert, Finset.mem_singleton,
        Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero]; omega

private lemma prod_Icc_z2BarePlaquette_col (k a : ℤ) (n : ℕ) :
    (Finset.Icc a (a + (n : ℤ))).noncommProd (fun l ↦ z2BarePlaquette (k, l))
        (fun l₁ _ l₂ _ _ ↦ z2BarePlaquette_comm (k, l₁) (k, l₂)) =
      lpPauliZProdOp {(k, a), (k + 1, a), (k, a + (n : ℤ) + 1), (k + 1, a + (n : ℤ) + 1)} := by
  induction n with
  | zero =>
      simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.noncommProd_singleton,
        z2BarePlaquette_def]
      congr 1; ext ⟨x, y⟩; simp [mem_z2PlaqSupport, Prod.ext_iff]
  | succ n ih =>
      have hIcc : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ)) =
          insert (a + (n : ℤ) + 1) (Finset.Icc a (a + (n : ℤ))) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hcong : (Finset.Icc a (a + ((n + 1 : ℕ) : ℤ))).noncommProd
            (fun l ↦ z2BarePlaquette (k, l))
            (fun l₁ _ l₂ _ _ ↦ z2BarePlaquette_comm (k, l₁) (k, l₂)) =
          (insert (a + (n : ℤ) + 1) (Finset.Icc a (a + (n : ℤ)))).noncommProd
            (fun l ↦ z2BarePlaquette (k, l))
            (fun l₁ _ l₂ _ _ ↦ z2BarePlaquette_comm (k, l₁) (k, l₂)) :=
        Finset.noncommProd_congr hIcc (fun _ _ ↦ rfl) _
      refine hcong.trans ((Finset.noncommProd_insert_of_notMem _ _ _ _
        (by simp only [Finset.mem_Icc]; omega)).trans ?_)
      refine (congrArg (z2BarePlaquette (k, a + (n : ℤ) + 1) * ·) ih).trans ?_
      rw [z2BarePlaquette_def, lpPauliZProdOp_mul]
      congr 1; ext ⟨x, y⟩
      simp only [Finset.mem_symmDiff, mem_z2PlaqSupport, Finset.mem_insert, Finset.mem_singleton,
        Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero]; omega

/-- Telescoping identity: `rowPlaqBoundaryProd M l` acts only on the four corners at
`x = -(M + 1)` and `x = M + 2`, completely outside `lpWindow M ×ˢ lpWindow M`. -/
theorem rowPlaqBoundaryProd_eq (M : ℕ) (l : ℤ) :
    rowPlaqBoundaryProd M l = lpPauliZProdOp {(-(M : ℤ) - 1, l), (-(M : ℤ) - 1, l + 1),
      ((M : ℤ) + 2, l), ((M : ℤ) + 2, l + 1)} := by
  have hIcc : lpWindow (M + 1) =
      Finset.Icc (-(M : ℤ) - 1) (-(M : ℤ) - 1 + ((2 * M + 2 : ℕ) : ℤ)) := by
    ext k; simp only [mem_lpWindow, Finset.mem_Icc]; omega
  have hcong : rowPlaqBoundaryProd M l =
      (Finset.Icc (-(M : ℤ) - 1) (-(M : ℤ) - 1 + ((2 * M + 2 : ℕ) : ℤ))).noncommProd
        (fun k ↦ z2BarePlaquette (k, l))
        (fun k₁ _ k₂ _ _ ↦ z2BarePlaquette_comm (k₁, l) (k₂, l)) := by
    rw [rowPlaqBoundaryProd_def]; exact Finset.noncommProd_congr hIcc (fun _ _ ↦ rfl) _
  refine hcong.trans ?_
  rw [prod_Icc_z2BarePlaquette_row]
  congr 1; ext ⟨x, y⟩; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega

/-- Telescoping identity: `colPlaqBoundaryProd M k` acts only on the four corners at
`y = -(M + 1)` and `y = M + 2`, completely outside `lpWindow M ×ˢ lpWindow M`. -/
theorem colPlaqBoundaryProd_eq (M : ℕ) (k : ℤ) :
    colPlaqBoundaryProd M k = lpPauliZProdOp {(k, -(M : ℤ) - 1), (k + 1, -(M : ℤ) - 1),
      (k, (M : ℤ) + 2), (k + 1, (M : ℤ) + 2)} := by
  have hIcc : lpWindow (M + 1) =
      Finset.Icc (-(M : ℤ) - 1) (-(M : ℤ) - 1 + ((2 * M + 2 : ℕ) : ℤ)) := by
    ext l; simp only [mem_lpWindow, Finset.mem_Icc]; omega
  have hcong : colPlaqBoundaryProd M k =
      (Finset.Icc (-(M : ℤ) - 1) (-(M : ℤ) - 1 + ((2 * M + 2 : ℕ) : ℤ))).noncommProd
        (fun l ↦ z2BarePlaquette (k, l))
        (fun l₁ _ l₂ _ _ ↦ z2BarePlaquette_comm (k, l₁) (k, l₂)) := by
    rw [colPlaqBoundaryProd_def]; exact Finset.noncommProd_congr hIcc (fun _ _ ↦ rfl) _
  refine hcong.trans ?_
  rw [prod_Icc_z2BarePlaquette_col]
  congr 1; ext ⟨x, y⟩; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]; omega

@[simp] lemma rowPlaqBoundaryProd_mul_self (M : ℕ) (l : ℤ) :
    rowPlaqBoundaryProd M l * rowPlaqBoundaryProd M l = 1 := by
  rw [rowPlaqBoundaryProd_eq, lpPauliZProdOp_mul_self]

@[simp] lemma colPlaqBoundaryProd_mul_self (M : ℕ) (k : ℤ) :
    colPlaqBoundaryProd M k * colPlaqBoundaryProd M k = 1 := by
  rw [colPlaqBoundaryProd_eq, lpPauliZProdOp_mul_self]

private lemma conjStarAlgAut_lpPauliZProdOp_of_z2BoxSupported {M : ℕ}
    {U : unitary (z2Space →L[ℂ] z2Space)} (hU : z2BoxSupported M U) (s : Finset (ℤ × ℤ))
    (hs : ∀ q ∈ s, q ∉ lpWindow M ×ˢ lpWindow M) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) U (lpPauliZProdOp s) = lpPauliZProdOp s := by
  have hcomm : Commute (U : z2Space →L[ℂ] z2Space) (lpPauliZProdOp s) := by
    induction s using Finset.induction_on with
    | empty => simp [Commute.one_right]
    | insert q s hq ih =>
        have hsym : symmDiff {q} s = insert q s := by
          ext p; by_cases hp : p = q <;> simp [Finset.mem_symmDiff, hp, hq]
        rw [← hsym, ← lpPauliZProdOp_mul, lpPauliZProdOp_singleton]
        exact (hU q (hs q (Finset.mem_insert_self q s))).2.mul_right
          (ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
  rw [Unitary.conjStarAlgAut_apply, hcomm.eq, mul_assoc, (Unitary.mem_iff.mp U.prop).2, mul_one]

/-- Every unitary supported in `lpWindow M ×ˢ lpWindow M` leaves `rowPlaqBoundaryProd M l`
invariant. -/
theorem conjStarAlgAut_z2BoxSupported_rowPlaqBoundaryProd {M : ℕ}
    {U : unitary (z2Space →L[ℂ] z2Space)} (hU : z2BoxSupported M U) (l : ℤ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) U (rowPlaqBoundaryProd M l) =
      rowPlaqBoundaryProd M l := by
  rw [rowPlaqBoundaryProd_eq]
  refine conjStarAlgAut_lpPauliZProdOp_of_z2BoxSupported hU _ fun q hq ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    (simp only [Finset.mem_product, mem_lpWindow, not_and, not_le]; intro _ _; omega)

/-- Every unitary supported in `lpWindow M ×ˢ lpWindow M` leaves `colPlaqBoundaryProd M k`
invariant. -/
theorem conjStarAlgAut_z2BoxSupported_colPlaqBoundaryProd {M : ℕ}
    {U : unitary (z2Space →L[ℂ] z2Space)} (hU : z2BoxSupported M U) (k : ℤ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) U (colPlaqBoundaryProd M k) =
      colPlaqBoundaryProd M k := by
  rw [colPlaqBoundaryProd_eq]
  refine conjStarAlgAut_lpPauliZProdOp_of_z2BoxSupported hU _ fun q hq ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    (simp only [Finset.mem_product, mem_lpWindow, not_and, not_le]; intro _ _; omega)

private lemma noncommProd_smul_z2 {α : Type*} (s : Finset α) (c : α → ℂ)
    (f : α → z2Space →L[ℂ] z2Space) (hf : (↑s : Set α).Pairwise (Function.onFun Commute f))
    (hcf : (↑s : Set α).Pairwise (Function.onFun Commute (fun a ↦ c a • f a))) :
    s.noncommProd (fun a ↦ c a • f a) hcf = (∏ a ∈ s, c a) • s.noncommProd f hf := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
        Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.prod_insert ha,
        ih (hf.mono (Finset.subset_insert a s)) (hcf.mono (Finset.subset_insert a s)),
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

private lemma plaquetteMap_boundary_contradiction {M : ℕ} (U : unitary (z2Space →L[ℂ] z2Space))
    (f : ℤ → ℤ × ℤ) (P : z2Space →L[ℂ] z2Space)
    (hP_def : P = (lpWindow (M + 1)).noncommProd (fun t ↦ z2BarePlaquette (f t))
      (fun t₁ _ t₂ _ _ ↦ z2BarePlaquette_comm (f t₁) (f t₂)))
    (hP_sq : P * P = 1) (hP_inv : Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) U P = P)
    (hf_mem : ∀ t ∈ lpWindow (M + 1), f t ∈ lpWindow (M + 1) ×ˢ lpWindow (M + 1))
    (s₁ s₂ : ℤ × ℤ → ℂ) (hs₁ : (∏ t ∈ lpWindow (M + 1), s₁ (f t)) = -1)
    (hs₂ : (∏ t ∈ lpWindow (M + 1), s₂ (f t)) = 1)
    (hmap : ∀ q ∈ lpWindow (M + 1) ×ˢ lpWindow (M + 1),
      Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) U (s₁ q • z2BarePlaquette q) =
        s₂ q • z2BarePlaquette q) : False := by
  let Φ := Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) U
  have hc0 : ((↑(lpWindow (M + 1)) : Set ℤ)).Pairwise
      (Function.onFun Commute fun t ↦ z2BarePlaquette (f t)) :=
    fun t₁ _ t₂ _ _ ↦ z2BarePlaquette_comm (f t₁) (f t₂)
  have hc1 : ((↑(lpWindow (M + 1)) : Set ℤ)).Pairwise
      (Function.onFun Commute fun t ↦ s₁ (f t) • z2BarePlaquette (f t)) :=
    fun t₁ ht₁ t₂ ht₂ hne ↦ ((hc0 ht₁ ht₂ hne).smul_left _).smul_right _
  have hc2 : ((↑(lpWindow (M + 1)) : Set ℤ)).Pairwise
      (Function.onFun Commute fun t ↦ s₂ (f t) • z2BarePlaquette (f t)) :=
    fun t₁ ht₁ t₂ ht₂ hne ↦ ((hc0 ht₁ ht₂ hne).smul_left _).smul_right _
  have hlhs : Φ ((lpWindow (M + 1)).noncommProd (fun t ↦ s₁ (f t) • z2BarePlaquette (f t)) hc1) =
      (-1 : ℂ) • P := by
    rw [noncommProd_smul_z2 _ _ _ hc0 hc1, hs₁, ← hP_def, map_smul, hP_inv]
  have hc1Φ : ((↑(lpWindow (M + 1)) : Set ℤ)).Pairwise
      (Function.onFun Commute fun t ↦ Φ (s₁ (f t) • z2BarePlaquette (f t))) :=
    fun t₁ ht₁ t₂ ht₂ hne ↦ (hc1 ht₁ ht₂ hne).map Φ
  have hcong : (lpWindow (M + 1)).noncommProd
        (fun t ↦ Φ (s₁ (f t) • z2BarePlaquette (f t))) hc1Φ =
      (lpWindow (M + 1)).noncommProd (fun t ↦ s₂ (f t) • z2BarePlaquette (f t)) hc2 :=
    Finset.noncommProd_congr rfl (fun t ht ↦ hmap (f t) (hf_mem t ht)) hc1Φ
  have hrhs : Φ ((lpWindow (M + 1)).noncommProd (fun t ↦ s₁ (f t) • z2BarePlaquette (f t)) hc1) =
      (1 : ℂ) • P := by
    refine (Finset.map_noncommProd _ _ _ Φ).trans (hcong.trans ?_)
    rw [noncommProd_smul_z2 _ _ _ hc0 hc2, hs₂, ← hP_def]
  have heq : (-1 : ℂ) • P = (1 : ℂ) • P := hlhs.symm.trans hrhs
  have h1 : (-1 : ℂ) • (1 : z2Space →L[ℂ] z2Space) = 1 := by
    have hmul := congr_arg (· * P) heq
    rwa [smul_mul_assoc, smul_mul_assoc, hP_sq, one_smul] at hmul
  have hv := congr_arg (fun A : z2Space →L[ℂ] z2Space ↦
    A (lpKet (fun _ ↦ false)) (fun _ ↦ false)) h1
  simp only [smul_apply, one_apply_eq_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lpKet_apply_self, mul_one] at hv
  norm_num at hv

private lemma rowSign_prod_ne (M : ℕ) {i j i' j' : ℤ} (hi : i ∈ lpWindow (M + 1))
    (hj : j ∈ lpWindow M) (hne : j ≠ j') :
    ∃ l ∈ lpWindow (M + 1),
      (∏ k ∈ lpWindow (M + 1), z2EtaRowSign i j (k, l)) = -1 ∧
      (∏ k ∈ lpWindow (M + 1), z2EtaRowSign i' j' (k, l)) = 1 := by
  rw [mem_lpWindow] at hj
  by_cases hstep : j' = j + 1
  · refine ⟨j - 1, mem_lpWindow.mpr (by omega), ?_, ?_⟩
    · rw [Finset.prod_congr rfl fun k _ ↦ show z2EtaRowSign i j (k, j - 1) =
          if k = i then (-1 : ℂ) else 1 by
          simp only [z2EtaRowSign_def, Prod.ext_iff]; split_ifs <;> simp_all,
        Finset.prod_ite_eq']
      simp [hi]
    · refine Finset.prod_eq_one fun k _ ↦ ?_
      simp only [z2EtaRowSign_def, Prod.ext_iff]; split_ifs with h
      · exfalso; omega
      · rfl
  · refine ⟨j, mem_lpWindow.mpr (by omega), ?_, ?_⟩
    · rw [Finset.prod_congr rfl fun k _ ↦ show z2EtaRowSign i j (k, j) =
          if k = i then (-1 : ℂ) else 1 by
          simp only [z2EtaRowSign_def, Prod.ext_iff]; split_ifs <;> simp_all,
        Finset.prod_ite_eq']
      simp [hi]
    · refine Finset.prod_eq_one fun k _ ↦ ?_
      simp only [z2EtaRowSign_def, Prod.ext_iff]; split_ifs with h
      · exfalso; omega
      · rfl

private lemma colSign_prod_ne (M : ℕ) {i j i' j' : ℤ} (hj : j ∈ lpWindow (M + 1))
    (hi : i ∈ lpWindow M) (hne : i ≠ i') :
    ∃ k ∈ lpWindow (M + 1),
      (∏ l ∈ lpWindow (M + 1), z2EtaColSign i j (k, l)) = -1 ∧
      (∏ l ∈ lpWindow (M + 1), z2EtaColSign i' j' (k, l)) = 1 := by
  rw [mem_lpWindow] at hi
  by_cases hstep : i' = i + 1
  · refine ⟨i - 1, mem_lpWindow.mpr (by omega), ?_, ?_⟩
    · rw [Finset.prod_congr rfl fun l _ ↦ show z2EtaColSign i j (i - 1, l) =
          if l = j then (-1 : ℂ) else 1 by
          simp only [z2EtaColSign_def, Prod.ext_iff]; split_ifs <;> simp_all,
        Finset.prod_ite_eq']
      simp [hj]
    · refine Finset.prod_eq_one fun l _ ↦ ?_
      simp only [z2EtaColSign_def, Prod.ext_iff]; split_ifs with h
      · exfalso; omega
      · rfl
  · refine ⟨i, mem_lpWindow.mpr (by omega), ?_, ?_⟩
    · rw [Finset.prod_congr rfl fun l _ ↦ show z2EtaColSign i j (i, l) =
          if l = j then (-1 : ℂ) else 1 by
          simp only [z2EtaColSign_def, Prod.ext_iff]; split_ifs <;> simp_all,
        Finset.prod_ite_eq']
      simp [hj]
    · refine Finset.prod_eq_one fun l _ ↦ ?_
      simp only [z2EtaColSign_def, Prod.ext_iff]; split_ifs with h
      · exfalso; omega
      · rfl

/-- No box-supported unitary can map the horizontal $\eta$-defect plaquette signs from row `j` to
a different row `j' ≠ j` (L648 perpendicular immobility). -/
theorem no_z2BoxSupported_plaquetteMap_etaRow {M : ℕ} {i j i' j' : ℤ}
    (hi : i ∈ lpWindow (M + 1)) (hj : j ∈ lpWindow M) (hne : j ≠ j') :
    ¬ ∃ U : unitary (z2Space →L[ℂ] z2Space), z2BoxSupported M U ∧
      ∀ q ∈ lpWindow (M + 1) ×ˢ lpWindow (M + 1),
        Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) U
          (z2EtaRowSign i j q • z2BarePlaquette q) = z2EtaRowSign i' j' q • z2BarePlaquette q := by
  rintro ⟨U, hU, hmap⟩
  rcases rowSign_prod_ne M hi hj hne with ⟨l, hl, hs₁, hs₂⟩
  exact plaquetteMap_boundary_contradiction U (fun k ↦ (k, l)) (rowPlaqBoundaryProd M l)
    (rowPlaqBoundaryProd_def M l) (rowPlaqBoundaryProd_mul_self M l)
    (conjStarAlgAut_z2BoxSupported_rowPlaqBoundaryProd hU l)
    (fun k hk ↦ Finset.mem_product.mpr ⟨hk, hl⟩) _ _ hs₁ hs₂ hmap

/-- No box-supported unitary can map the vertical $\eta$-defect plaquette signs from column `i`
to a different column `i' ≠ i` (L648 perpendicular immobility). -/
theorem no_z2BoxSupported_plaquetteMap_etaCol {M : ℕ} {i j i' j' : ℤ}
    (hj : j ∈ lpWindow (M + 1)) (hi : i ∈ lpWindow M) (hne : i ≠ i') :
    ¬ ∃ U : unitary (z2Space →L[ℂ] z2Space), z2BoxSupported M U ∧
      ∀ q ∈ lpWindow (M + 1) ×ˢ lpWindow (M + 1),
        Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) U
          (z2EtaColSign i j q • z2BarePlaquette q) = z2EtaColSign i' j' q • z2BarePlaquette q := by
  rintro ⟨U, hU, hmap⟩
  rcases colSign_prod_ne M hj hi hne with ⟨k, hk, hs₁, hs₂⟩
  exact plaquetteMap_boundary_contradiction U (fun l ↦ (k, l)) (colPlaqBoundaryProd M k)
    (colPlaqBoundaryProd_def M k) (colPlaqBoundaryProd_mul_self M k)
    (conjStarAlgAut_z2BoxSupported_colPlaqBoundaryProd hU k)
    (fun l hl ↦ Finset.mem_product.mpr ⟨hk, hl⟩) _ _ hs₁ hs₂ hmap

/-- No box-supported unitary can map a single-fracton plaquette configuration at `(i, j)` to any
distinct site `(i', j') ≠ (i, j)` (L666--668 fracton immobility). -/
theorem no_z2BoxSupported_plaquetteMap_fracton {M : ℕ} {i j i' j' : ℤ}
    (hi : i ∈ lpWindow (M + 1)) (hj : j ∈ lpWindow (M + 1)) (hne : (i, j) ≠ (i', j')) :
    ¬ ∃ U : unitary (z2Space →L[ℂ] z2Space), z2BoxSupported M U ∧
      ∀ q ∈ lpWindow (M + 1) ×ˢ lpWindow (M + 1),
        Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) U
          (z2FractonSign i j q • z2BarePlaquette q) =
          z2FractonSign i' j' q • z2BarePlaquette q := by
  rintro ⟨U, hU, hmap⟩
  by_cases hjj : j = j'
  · have hii : i ≠ i' := fun h ↦ hne (Prod.ext h hjj)
    refine plaquetteMap_boundary_contradiction U (fun l ↦ (i, l)) (colPlaqBoundaryProd M i)
      (colPlaqBoundaryProd_def M i) (colPlaqBoundaryProd_mul_self M i)
      (conjStarAlgAut_z2BoxSupported_colPlaqBoundaryProd hU i)
      (fun l hl ↦ Finset.mem_product.mpr ⟨hi, hl⟩) _ _ ?_ ?_ hmap
    · simp [z2FractonSign_def, Prod.ext_iff, Finset.prod_ite_eq', hj]
    · exact Finset.prod_eq_one fun l _ ↦ by simp [z2FractonSign_def, Prod.ext_iff, hii]
  · refine plaquetteMap_boundary_contradiction U (fun k ↦ (k, j)) (rowPlaqBoundaryProd M j)
      (rowPlaqBoundaryProd_def M j) (rowPlaqBoundaryProd_mul_self M j)
      (conjStarAlgAut_z2BoxSupported_rowPlaqBoundaryProd hU j)
      (fun k hk ↦ Finset.mem_product.mpr ⟨hk, hj⟩) _ _ ?_ ?_ hmap
    · simp [z2FractonSign_def, Prod.ext_iff, Finset.prod_ite_eq', hi]
    · exact Finset.prod_eq_one fun k _ ↦ by simp [z2FractonSign_def, Prod.ext_iff, hjj]

private lemma noncommProd_apply_eigen {α : Type*} (S : Finset α)
    (f : α → z2Space →L[ℂ] z2Space) (hf : (↑S : Set α).Pairwise (Function.onFun Commute f))
    (c : α → ℂ) (φ : z2Space) (hφ : ∀ a ∈ S, f a φ = c a • φ) :
    (S.noncommProd f hf) φ = (∏ a ∈ S, c a) • φ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.noncommProd_insert_of_notMem S a f hf ha, Finset.prod_insert ha,
        mul_apply_eq_comp, ih (hf.mono (Finset.subset_insert a S))
          (fun x hx ↦ hφ x (Finset.mem_insert_of_mem hx)),
        map_smul, hφ a (Finset.mem_insert_self a S), smul_smul, mul_comm]

private lemma eigenstate_contradiction_of_boundary {U : unitary (z2Space →L[ℂ] z2Space)}
    {P : z2Space →L[ℂ] z2Space}
    (hcomm : Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) U P = P)
    {ψ : z2Space} (hψ : ψ ≠ 0) (hp1 : P ψ = (-1 : ℂ) • ψ)
    (hp2 : P ((U : z2Space →L[ℂ] z2Space) ψ) = (U : z2Space →L[ℂ] z2Space) ψ) : False := by
  have hPU : (U : z2Space →L[ℂ] z2Space) * P = P * (U : z2Space →L[ℂ] z2Space) := by
    have h1 := congr_arg (· * (U : z2Space →L[ℂ] z2Space)) hcomm
    rwa [Unitary.conjStarAlgAut_apply, mul_assoc, (Unitary.mem_iff.mp U.prop).1, mul_one] at h1
  have hu1 : P ((U : z2Space →L[ℂ] z2Space) ψ) = (-1 : ℂ) • ((U : z2Space →L[ℂ] z2Space) ψ) := by
    rw [← mul_apply_eq_comp, ← hPU, mul_apply_eq_comp, hp1, map_smul]
  have hu0 : (2 : ℂ) • ((U : z2Space →L[ℂ] z2Space) ψ) = 0 := by
    have h := hp2.symm.trans hu1
    rw [← sub_eq_zero, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ] at h; exact h
  have hUψ : (U : z2Space →L[ℂ] z2Space) ψ = 0 := (smul_eq_zero.mp hu0).resolve_left (by norm_num)
  have hψ0 : ψ = 0 := by
    have h := congr_arg ((star U : unitary (z2Space →L[ℂ] z2Space)) : z2Space →L[ℂ] z2Space) hUψ
    rwa [← mul_apply_eq_comp, ← MulMemClass.coe_mul, Unitary.star_mul_self, OneMemClass.coe_one,
      one_apply_eq_self, map_zero] at h
  exact hψ hψ0

/-- Eigenstate-sector immobility for horizontal $\eta$-defects: no box-supported unitary moves
a nonzero common plaquette eigenstate from row `j` to `j' ≠ j`. -/
theorem no_z2BoxSupported_eigenstate_etaRow {M : ℕ} {i j i' j' : ℤ}
    (hi : i ∈ lpWindow (M + 1)) (hj : j ∈ lpWindow M) (hne : j ≠ j')
    {U : unitary (z2Space →L[ℂ] z2Space)} (hU : z2BoxSupported M U) {ψ : z2Space} (hψ : ψ ≠ 0)
    (h1 : ∀ q ∈ lpWindow (M + 1) ×ˢ lpWindow (M + 1),
      z2BarePlaquette q ψ = z2EtaRowSign i j q • ψ)
    (h2 : ∀ q ∈ lpWindow (M + 1) ×ˢ lpWindow (M + 1),
      z2BarePlaquette q ((U : z2Space →L[ℂ] z2Space) ψ) =
        z2EtaRowSign i' j' q • ((U : z2Space →L[ℂ] z2Space) ψ)) : False := by
  rcases rowSign_prod_ne M hi hj hne with ⟨l, hl, hs₁, hs₂⟩
  refine eigenstate_contradiction_of_boundary
    (conjStarAlgAut_z2BoxSupported_rowPlaqBoundaryProd hU l) hψ ?_ ?_
  · rw [rowPlaqBoundaryProd_def]
    exact (noncommProd_apply_eigen _ _ _ _ _ fun k hk ↦
      h1 (k, l) (Finset.mem_product.mpr ⟨hk, hl⟩)).trans (by rw [hs₁])
  · rw [rowPlaqBoundaryProd_def]
    exact (noncommProd_apply_eigen _ _ _ _ _ fun k hk ↦
      h2 (k, l) (Finset.mem_product.mpr ⟨hk, hl⟩)).trans (by rw [hs₂, one_smul])

/-- Eigenstate-sector immobility for vertical $\eta$-defects: no box-supported unitary moves a
nonzero common plaquette eigenstate from column `i` to `i' ≠ i`. -/
theorem no_z2BoxSupported_eigenstate_etaCol {M : ℕ} {i j i' j' : ℤ}
    (hj : j ∈ lpWindow (M + 1)) (hi : i ∈ lpWindow M) (hne : i ≠ i')
    {U : unitary (z2Space →L[ℂ] z2Space)} (hU : z2BoxSupported M U) {ψ : z2Space} (hψ : ψ ≠ 0)
    (h1 : ∀ q ∈ lpWindow (M + 1) ×ˢ lpWindow (M + 1),
      z2BarePlaquette q ψ = z2EtaColSign i j q • ψ)
    (h2 : ∀ q ∈ lpWindow (M + 1) ×ˢ lpWindow (M + 1),
      z2BarePlaquette q ((U : z2Space →L[ℂ] z2Space) ψ) =
        z2EtaColSign i' j' q • ((U : z2Space →L[ℂ] z2Space) ψ)) : False := by
  rcases colSign_prod_ne M hj hi hne with ⟨k, hk, hs₁, hs₂⟩
  refine eigenstate_contradiction_of_boundary
    (conjStarAlgAut_z2BoxSupported_colPlaqBoundaryProd hU k) hψ ?_ ?_
  · rw [colPlaqBoundaryProd_def]
    exact (noncommProd_apply_eigen _ _ _ _ _ fun l hl ↦
      h1 (k, l) (Finset.mem_product.mpr ⟨hk, hl⟩)).trans (by rw [hs₁])
  · rw [colPlaqBoundaryProd_def]
    exact (noncommProd_apply_eigen _ _ _ _ _ fun l hl ↦
      h2 (k, l) (Finset.mem_product.mpr ⟨hk, hl⟩)).trans (by rw [hs₂, one_smul])

/-- Eigenstate-sector immobility for single fractons: no box-supported unitary moves a nonzero
common plaquette eigenstate from `(i, j)` to `(i', j') ≠ (i, j)`. -/
theorem no_z2BoxSupported_eigenstate_fracton {M : ℕ} {i j i' j' : ℤ}
    (hi : i ∈ lpWindow (M + 1)) (hj : j ∈ lpWindow (M + 1)) (hne : (i, j) ≠ (i', j'))
    {U : unitary (z2Space →L[ℂ] z2Space)} (hU : z2BoxSupported M U) {ψ : z2Space} (hψ : ψ ≠ 0)
    (h1 : ∀ q ∈ lpWindow (M + 1) ×ˢ lpWindow (M + 1),
      z2BarePlaquette q ψ = z2FractonSign i j q • ψ)
    (h2 : ∀ q ∈ lpWindow (M + 1) ×ˢ lpWindow (M + 1),
      z2BarePlaquette q ((U : z2Space →L[ℂ] z2Space) ψ) =
        z2FractonSign i' j' q • ((U : z2Space →L[ℂ] z2Space) ψ)) : False := by
  by_cases hjj : j = j'
  · have hii : i ≠ i' := fun h ↦ hne (Prod.ext h hjj)
    refine eigenstate_contradiction_of_boundary
      (conjStarAlgAut_z2BoxSupported_colPlaqBoundaryProd hU i) hψ ?_ ?_
    · rw [colPlaqBoundaryProd_def]
      refine (noncommProd_apply_eigen _ _ _ _ _ fun l hl ↦
        h1 (i, l) (Finset.mem_product.mpr ⟨hi, hl⟩)).trans ?_
      simp [z2FractonSign_def, Prod.ext_iff, Finset.prod_ite_eq', hj]
    · rw [colPlaqBoundaryProd_def]
      refine (noncommProd_apply_eigen _ _ _ _ _ fun l hl ↦
        h2 (i, l) (Finset.mem_product.mpr ⟨hi, hl⟩)).trans ?_
      rw [Finset.prod_eq_one fun l _ ↦ by simp [z2FractonSign_def, Prod.ext_iff, hii], one_smul]
  · refine eigenstate_contradiction_of_boundary
      (conjStarAlgAut_z2BoxSupported_rowPlaqBoundaryProd hU j) hψ ?_ ?_
    · rw [rowPlaqBoundaryProd_def]
      refine (noncommProd_apply_eigen _ _ _ _ _ fun k hk ↦
        h1 (k, j) (Finset.mem_product.mpr ⟨hk, hj⟩)).trans ?_
      simp [z2FractonSign_def, Prod.ext_iff, Finset.prod_ite_eq', hi]
    · rw [rowPlaqBoundaryProd_def]
      refine (noncommProd_apply_eigen _ _ _ _ _ fun k hk ↦
        h2 (k, j) (Finset.mem_product.mpr ⟨hk, hj⟩)).trans ?_
      rw [Finset.prod_eq_one fun k _ ↦ by simp [z2FractonSign_def, Prod.ext_iff, hjj], one_smul]

private lemma unitary_ket_eigen (U : unitary (z2Space →L[ℂ] z2Space)) (hU : U * U = 1)
    (s : ℤ × ℤ → ℂ) (hs : ∀ q, s q * s q = 1)
    (hconj : ∀ q, Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) U (z2BarePlaquette q) =
      s q • z2BarePlaquette q) :
    let ψ := (U : z2Space →L[ℂ] z2Space) (lpKet (fun _ ↦ false))
    ψ ≠ 0 ∧ ∀ q, z2BarePlaquette q ψ = s q • ψ := by
  let ket0 : z2Space := lpKet (fun _ ↦ false)
  refine ⟨fun h0 ↦ ?_, fun q ↦ ?_⟩
  · have h1 := congr_arg (U : z2Space →L[ℂ] z2Space) h0
    rw [← mul_apply_eq_comp, ← MulMemClass.coe_mul, hU, OneMemClass.coe_one, one_apply_eq_self,
      map_zero] at h1
    have hv := congr_arg (fun v : z2Space ↦ v (fun _ ↦ false)) h1
    simp only [lpKet_apply_self, lp.coeFn_zero, Pi.zero_apply] at hv; norm_num at hv
  · have hq := congr_arg (fun T ↦ s q • (T * (U : z2Space →L[ℂ] z2Space))) (hconj q)
    rw [Unitary.conjStarAlgAut_apply, mul_assoc, (Unitary.mem_iff.mp U.prop).1, mul_one,
      smul_mul_assoc, smul_smul, hs q, one_smul] at hq
    have hkq : z2BarePlaquette q ket0 = ket0 := by
      simp [z2BarePlaquette_def, lpPauliZProdOp_ket, ket0]
    have hact := DFunLike.congr_fun hq.symm ket0
    simpa only [mul_apply_eq_comp, smul_apply, hkq] using hact

/-- Non-vacuity of the $\eta^{\mathrm{row}}$-defect sector:
$\widehat\eta^{\mathrm{row}}_{i,j}|0\rangle$ is a nonzero common eigenstate with eigenvalue
profile `z2EtaRowSign i j`. -/
lemma z2EtaRowHalfString_ket_eigen (i j : ℤ) :
    let ψ := (z2EtaRowHalfString i j : z2Space →L[ℂ] z2Space) (lpKet (fun _ ↦ false))
    ψ ≠ 0 ∧ ∀ q, z2BarePlaquette q ψ = z2EtaRowSign i j q • ψ :=
  unitary_ket_eigen (z2EtaRowHalfString i j)
    (by rw [z2EtaRowHalfString_def, lpPauliXSetUnitary_mul_self])
    (z2EtaRowSign i j) (fun q ↦ by simp only [z2EtaRowSign_def]; split_ifs <;> norm_num)
    (conjStarAlgAut_z2EtaRowHalfString_z2BarePlaquette i j)

/-- Non-vacuity of the single-fracton defect sector: $\widehat f_{i,j}|0\rangle$ is a nonzero
common eigenstate with eigenvalue profile `z2FractonSign i j`. -/
lemma z2FractonMembrane_ket_eigen (i j : ℤ) :
    let ψ := (z2FractonMembrane i j : z2Space →L[ℂ] z2Space) (lpKet (fun _ ↦ false))
    ψ ≠ 0 ∧ ∀ q, z2BarePlaquette q ψ = z2FractonSign i j q • ψ :=
  unitary_ket_eigen (z2FractonMembrane i j)
    (by rw [z2FractonMembrane_def, lpPauliXSetUnitary_mul_self])
    (z2FractonSign i j) (fun q ↦ by simp only [z2FractonSign_def]; split_ifs <;> norm_num)
    (conjStarAlgAut_z2FractonMembrane_z2BarePlaquette i j)

private lemma z2PlaqSupport_inj {q₁ q₂ : ℤ × ℤ} (h : z2PlaqSupport q₁ = z2PlaqSupport q₂) :
    q₁ = q₂ := by
  have h1 : q₁ ∈ z2PlaqSupport q₂ := h ▸ mem_z2PlaqSupport.mpr (Or.inl rfl)
  have h2 : q₂ ∈ z2PlaqSupport q₁ := h.symm ▸ mem_z2PlaqSupport.mpr (Or.inl rfl)
  simp only [mem_z2PlaqSupport, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at h1 h2
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> ext <;> omega

private lemma plaqSumOrthog (A u : Finset (ℤ × ℤ)) (hu : u ⊆ A) :
    (∑ T ∈ A.powerset, ∏ p ∈ u, (bitSpin (decide (p ∈ T)) : ℂ)) =
      if u = ∅ then (A.powerset.card : ℂ) else 0 := by
  by_cases hue : u = ∅
  · subst hue; simp
  · simp only [hue, ↓reduceIte]
    obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hue
    refine Finset.sum_involution (fun T _ ↦ symmDiff T {p₀}) (fun T _ ↦ ?_) (fun T _ _ h ↦ ?_)
      (fun T hT ↦ ?_)
      (fun T _ ↦ by rw [symmDiff_assoc, symmDiff_self, symmDiff_bot])
    · rw [← Finset.insert_erase hp₀, Finset.prod_insert (Finset.notMem_erase p₀ u),
        Finset.prod_insert (Finset.notMem_erase p₀ u)]
      have hrest : (∏ p ∈ u.erase p₀, (bitSpin (decide (p ∈ symmDiff T {p₀})) : ℂ)) =
          ∏ p ∈ u.erase p₀, (bitSpin (decide (p ∈ T)) : ℂ) :=
        Finset.prod_congr rfl fun p hp ↦ by
          simp [Finset.mem_symmDiff, (Finset.mem_erase.mp hp).1]
      rw [hrest, ← add_mul, show (bitSpin (decide (p₀ ∈ T)) : ℂ) +
          (bitSpin (decide (p₀ ∈ symmDiff T {p₀})) : ℂ) = 0 by
        by_cases h : p₀ ∈ T <;> simp [Finset.mem_symmDiff, h], zero_mul]
    · have hmem : p₀ ∈ symmDiff T {p₀} ↔ p₀ ∈ T := by rw [h]
      simp [Finset.mem_symmDiff] at hmem
    · rw [Finset.mem_powerset] at hT ⊢
      intro p hp; rcases Finset.mem_symmDiff.mp hp with ⟨hpT, _⟩ | ⟨hp1, _⟩
      · exact hT hpT
      · rw [Finset.mem_singleton.mp hp1]; exact hu hp₀

private lemma conjStarAlgAut_lpPauliZProdUnitary_z2X (sz : Finset (ℤ × ℤ)) (q : ℤ × ℤ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) (lpPauliZProdUnitary sz) (z2X q) =
      (if q ∈ sz then (-1 : ℂ) else 1) • z2X q := by
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_lpPauliZProdUnitary,
    coe_lpPauliZProdUnitary, z2X_def, ← lpPauliXProdOp_singleton]
  have h := congr_arg (lpPauliZProdOp sz * ·) (lpPauliXProdOp_mul_lpPauliZProdOp_comm {q} sz)
  rw [mul_smul_comm, ← mul_assoc (lpPauliZProdOp sz) (lpPauliZProdOp sz),
    lpPauliZProdOp_mul_self, one_mul, ← mul_assoc] at h
  by_cases hq : q ∈ sz
  · have hinter : ({q} ∩ sz : Finset (ℤ × ℤ)) = {q} := by ext p; simp [hq]
    rw [hinter, Finset.card_singleton, pow_one] at h
    simp only [hq, ↓reduceIte]; exact h
  · have hinter : ({q} ∩ sz : Finset (ℤ × ℤ)) = ∅ := by ext p; simp [hq]
    rw [hinter, Finset.card_empty, pow_zero, one_smul] at h
    simp only [hq, ↓reduceIte, one_smul]; exact h

private lemma conj_pauliWord_z2SignedHam (sx sz : Finset (ℤ × ℤ)) (s₁ : ℤ × ℤ → ℂ)
    (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (lpPauliXProd sx * lpPauliZProdUnitary sz) (z2SignedHam s₁ R g) =
      - ∑ q ∈ lpWindow R ×ˢ lpWindow R,
        ((s₁ q * ((-1 : ℂ) ^ (z2PlaqSupport q ∩ sx).card) * (g⁻¹ : ℂ)) • z2BarePlaquette q +
          ((if q ∈ sz then (-1 : ℂ) else 1) * (g : ℂ)) • z2X q) := by
  rw [lpConj_mul, z2SignedHam_def, map_neg, map_neg, map_sum, map_sum]; congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hzB : Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (lpPauliZProdUnitary sz) (z2BarePlaquette q) = z2BarePlaquette q := by
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_lpPauliZProdUnitary,
      coe_lpPauliZProdUnitary, z2BarePlaquette_def, lpPauliZProdOp_comm, mul_assoc,
      lpPauliZProdOp_mul_self, mul_one]
  have hxB : Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (lpPauliXProd sx) (z2BarePlaquette q) =
      ((-1 : ℂ) ^ (z2PlaqSupport q ∩ sx).card) • z2BarePlaquette q := by
    rw [lpPauliXProd_def, z2BarePlaquette_def, conjStarAlgAut_lpPauliXSetUnitary_lpPauliZProd,
      ← Finset.coe_inter, Set.ncard_coe_finset]
  have hxX : Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) (lpPauliXProd sx) (z2X q) =
      z2X q := by rw [lpPauliXProd_def]; exact conjStarAlgAut_lpPauliXSetUnitary_z2X (↑sx) q
  rw [map_add, map_smul, map_smul, hzB, conjStarAlgAut_lpPauliZProdUnitary_z2X,
    map_add, map_smul, map_smul, map_smul, hxB, hxX, smul_smul, smul_smul]
  exact congrArg₂ (· + ·) (congrArg (· • z2BarePlaquette q) (by ring))
    (congrArg (· • z2X q) (by ring))

private lemma extract_plaquette_coeff_of_z2SignedHam_conj_eq {sx sz : Finset (ℤ × ℤ)}
    {s₁ s₂ : ℤ × ℤ → ℂ} {R : ℕ} {g : ℝ} (hg : g ≠ 0)
    (heq : Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (lpPauliXProd sx * lpPauliZProdUnitary sz) (z2SignedHam s₁ R g) = z2SignedHam s₂ R g)
    {q₀ : ℤ × ℤ} (hq₀ : q₀ ∈ lpWindow R ×ˢ lpWindow R) :
    s₁ q₀ * ((-1 : ℂ) ^ (z2PlaqSupport q₀ ∩ sx).card) = s₂ q₀ := by
  classical
  have hinnerX : ∀ (x : ℤ × ℤ → Bool) (q : ℤ × ℤ), ⟪lpKet x, z2X q (lpKet x)⟫_ℂ = 0 := by
    intro x q
    rw [z2X_def, ← coe_lpPauliXUnitary, lpPauliXUnitary_def, coe_lpPauliXSetUnitary,
      lpPauliXSetOp_ket, orthonormal_iff_ite.mp lpKet_orthonormal]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (by have := congr_fun h q; simp at this) id
  have hinnerB : ∀ (x : ℤ × ℤ → Bool) (q : ℤ × ℤ),
      ⟪lpKet x, z2BarePlaquette q (lpKet x)⟫_ℂ =
        ∏ p ∈ z2PlaqSupport q, (bitSpin (x p) : ℂ) := fun x q ↦ by
    rw [z2BarePlaquette_def, lpPauliZProdOp_ket, inner_smul_right,
      orthonormal_iff_ite.mp lpKet_orthonormal]; simp
  have hvanish : ∀ x : ℤ × ℤ → Bool,
      ∑ q ∈ lpWindow R ×ˢ lpWindow R,
        (s₁ q * ((-1 : ℂ) ^ (z2PlaqSupport q ∩ sx).card) - s₂ q) * (g⁻¹ : ℂ) *
          ∏ p ∈ z2PlaqSupport q, (bitSpin (x p) : ℂ) = 0 := fun x ↦ by
    have h0 := congr_arg (fun A : z2Space →L[ℂ] z2Space ↦ ⟪lpKet x, A (lpKet x)⟫_ℂ)
      ((conj_pauliWord_z2SignedHam sx sz s₁ R g).symm.trans heq)
    rw [z2SignedHam_def] at h0
    simp only [neg_apply, sum_apply, add_apply, smul_apply, inner_neg_right, inner_sum,
      inner_add_right, inner_smul_right, hinnerX, hinnerB, mul_zero, add_zero, neg_inj] at h0
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h0
    exact (Finset.sum_congr rfl fun q _ ↦ by ring).trans h0
  let A : Finset (ℤ × ℤ) := (lpWindow R ×ˢ lpWindow R).biUnion z2PlaqSupport
  have hsum := Finset.sum_eq_zero (s := A.powerset) (f := fun T ↦
    (∏ p ∈ z2PlaqSupport q₀, (bitSpin (decide (p ∈ T)) : ℂ)) *
      ∑ q ∈ lpWindow R ×ˢ lpWindow R,
        (s₁ q * ((-1 : ℂ) ^ (z2PlaqSupport q ∩ sx).card) - s₂ q) * (g⁻¹ : ℂ) *
          ∏ p ∈ z2PlaqSupport q, (bitSpin (decide (p ∈ T)) : ℂ))
    (fun T _ ↦ by rw [hvanish, mul_zero])
  simp_rw [Finset.mul_sum] at hsum; rw [Finset.sum_comm] at hsum
  have hterm : ∀ q ∈ lpWindow R ×ˢ lpWindow R,
      (∑ T ∈ A.powerset, (∏ p ∈ z2PlaqSupport q₀, (bitSpin (decide (p ∈ T)) : ℂ)) *
        ((s₁ q * ((-1 : ℂ) ^ (z2PlaqSupport q ∩ sx).card) - s₂ q) * (g⁻¹ : ℂ) *
          ∏ p ∈ z2PlaqSupport q, (bitSpin (decide (p ∈ T)) : ℂ))) =
      if q = q₀ then (A.powerset.card : ℂ) *
        ((s₁ q₀ * ((-1 : ℂ) ^ (z2PlaqSupport q₀ ∩ sx).card) - s₂ q₀) * (g⁻¹ : ℂ)) else 0 := by
    intro q hq
    have hprod_symm : ∀ T : Finset (ℤ × ℤ),
        (∏ p ∈ z2PlaqSupport q₀, (bitSpin (decide (p ∈ T)) : ℂ)) *
          ((s₁ q * ((-1 : ℂ) ^ (z2PlaqSupport q ∩ sx).card) - s₂ q) * (g⁻¹ : ℂ) *
            ∏ p ∈ z2PlaqSupport q, (bitSpin (decide (p ∈ T)) : ℂ)) =
        ((s₁ q * ((-1 : ℂ) ^ (z2PlaqSupport q ∩ sx).card) - s₂ q) * (g⁻¹ : ℂ)) *
          ∏ p ∈ symmDiff (z2PlaqSupport q₀) (z2PlaqSupport q),
            (bitSpin (decide (p ∈ T)) : ℂ) := fun T ↦ by
      rw [mul_left_comm]; congr 1
      have hsub (u : Finset (ℤ × ℤ)) (hu : u ⊆ z2PlaqSupport q₀ ∪ z2PlaqSupport q) :
          (∏ p ∈ u, (bitSpin (decide (p ∈ T)) : ℂ)) =
          ∏ p ∈ z2PlaqSupport q₀ ∪ z2PlaqSupport q,
            if p ∈ u then (bitSpin (decide (p ∈ T)) : ℂ) else 1 := by
        rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hu]
      rw [hsub (z2PlaqSupport q₀) Finset.subset_union_left,
        hsub (z2PlaqSupport q) Finset.subset_union_right,
        hsub (symmDiff (z2PlaqSupport q₀) (z2PlaqSupport q)) Finset.symmDiff_subset_union,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by
        by_cases h1 : p ∈ z2PlaqSupport q₀ <;> by_cases h2 : p ∈ z2PlaqSupport q <;>
          by_cases h3 : p ∈ T <;> simp [Finset.mem_symmDiff, h1, h2, h3]
    simp_rw [hprod_symm, ← Finset.mul_sum]
    have hsubA : symmDiff (z2PlaqSupport q₀) (z2PlaqSupport q) ⊆ A :=
      Finset.symmDiff_subset_union.trans (Finset.union_subset
        (Finset.subset_biUnion_of_mem z2PlaqSupport hq₀)
        (Finset.subset_biUnion_of_mem z2PlaqSupport hq))
    rw [plaqSumOrthog A _ hsubA]
    have hiff : symmDiff (z2PlaqSupport q₀) (z2PlaqSupport q) = ∅ ↔ q = q₀ := by
      refine ⟨fun h ↦ (z2PlaqSupport_inj ?_).symm,
        fun h ↦ by subst h; rw [symmDiff_self, Finset.bot_eq_empty]⟩
      ext p; have hp := Finset.ext_iff.mp h p
      simp only [Finset.mem_symmDiff, Finset.notMem_empty, iff_false] at hp
      tauto
    by_cases he : q = q₀
    · subst he; simp [mul_comm]
    · simp [hiff, he]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hsum
  simp only [hq₀, ↓reduceIte] at hsum
  have hcard0 : (A.powerset.card : ℂ) ≠ 0 := by
    rw [Finset.card_powerset, Nat.cast_ne_zero]; exact pow_ne_zero _ (by norm_num)
  have hgC : (g⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hg)
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hcard0)).resolve_right hgC)

private lemma z2BoxSupported_lpPauliXProd {M : ℕ} {sx : Finset (ℤ × ℤ)}
    (hsx : ∀ p ∈ sx, p ∈ lpWindow M ×ˢ lpWindow M) : z2BoxSupported M (lpPauliXProd sx) := by
  intro q hq
  have hqnsx : q ∉ sx := fun h ↦ hq (hsx q h)
  refine ⟨?_, ?_⟩
  · rw [Commute, SemiconjBy, lpPauliXProd_def, coe_lpPauliXSetUnitary,
      z2X_def, ← coe_lpPauliXUnitary, lpPauliXUnitary_def, coe_lpPauliXSetUnitary,
      lpPauliXSetOp_comm]
  · rw [Commute, SemiconjBy, coe_lpPauliXProd, z2Z_def, ← lpPauliZProdOp_singleton]
    simpa [hqnsx] using lpPauliXProdOp_mul_lpPauliZProdOp_comm sx {q}

private lemma z2BoxSupported_plaquetteMap_of_z2SignedHam_conj_eq {M R : ℕ}
    {sx sz : Finset (ℤ × ℤ)} {s₁ s₂ : ℤ × ℤ → ℂ} {g : ℝ} (hg : g ≠ 0) (hMR : M + 1 ≤ R)
    (hsx : ∀ p ∈ sx, p ∈ lpWindow M ×ˢ lpWindow M)
    (hconj : Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (lpPauliXProd sx * lpPauliZProdUnitary sz) (z2SignedHam s₁ R g) = z2SignedHam s₂ R g) :
    ∃ U : unitary (z2Space →L[ℂ] z2Space), z2BoxSupported M U ∧
      ∀ q ∈ lpWindow (M + 1) ×ˢ lpWindow (M + 1),
        Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space) U (s₁ q • z2BarePlaquette q) =
          s₂ q • z2BarePlaquette q := by
  refine ⟨lpPauliXProd sx, z2BoxSupported_lpPauliXProd hsx, fun q hq ↦ ?_⟩
  have hqR : q ∈ lpWindow R ×ˢ lpWindow R := by
    simp only [Finset.mem_product, mem_lpWindow] at hq ⊢; omega
  have hs := extract_plaquette_coeff_of_z2SignedHam_conj_eq hg hconj hqR
  rw [map_smul, lpPauliXProd_def, z2BarePlaquette_def,
    conjStarAlgAut_lpPauliXSetUnitary_lpPauliZProd, ← Finset.coe_inter, Set.ncard_coe_finset,
    smul_smul, hs]

/-- No finite-support Pauli unitary with Pauli-$X$ part supported in `lpWindow M ×ˢ lpWindow M`
can conjugate `z2EtaRowDefectHam i j R g` to `z2EtaRowDefectHam i' j' R g` (`j ≠ j'`, `g ≠ 0`). -/
theorem no_finitePauli_z2EtaRowDefectHam_move {M R : ℕ} {i j i' j' : ℤ} {g : ℝ}
    (hg : g ≠ 0) (hMR : M + 1 ≤ R) (hi : i ∈ lpWindow (M + 1)) (hj : j ∈ lpWindow M)
    (hne : j ≠ j') :
    ¬ ∃ sx sz : Finset (ℤ × ℤ), (∀ p ∈ sx, p ∈ lpWindow M ×ˢ lpWindow M) ∧
      Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
        (lpPauliXProd sx * lpPauliZProdUnitary sz) (z2EtaRowDefectHam i j R g) =
        z2EtaRowDefectHam i' j' R g := by
  rintro ⟨sx, sz, hsx, hconj⟩
  exact no_z2BoxSupported_plaquetteMap_etaRow (i' := i') hi hj hne
    (z2BoxSupported_plaquetteMap_of_z2SignedHam_conj_eq hg hMR hsx hconj)

/-- No finite-support Pauli unitary with Pauli-$X$ part supported in `lpWindow M ×ˢ lpWindow M`
can conjugate `z2EtaColDefectHam i j R g` to `z2EtaColDefectHam i' j' R g` (`i ≠ i'`, `g ≠ 0`). -/
theorem no_finitePauli_z2EtaColDefectHam_move {M R : ℕ} {i j i' j' : ℤ} {g : ℝ}
    (hg : g ≠ 0) (hMR : M + 1 ≤ R) (hj : j ∈ lpWindow (M + 1)) (hi : i ∈ lpWindow M)
    (hne : i ≠ i') :
    ¬ ∃ sx sz : Finset (ℤ × ℤ), (∀ p ∈ sx, p ∈ lpWindow M ×ˢ lpWindow M) ∧
      Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
        (lpPauliXProd sx * lpPauliZProdUnitary sz) (z2EtaColDefectHam i j R g) =
        z2EtaColDefectHam i' j' R g := by
  rintro ⟨sx, sz, hsx, hconj⟩
  exact no_z2BoxSupported_plaquetteMap_etaCol (j' := j') hj hi hne
    (z2BoxSupported_plaquetteMap_of_z2SignedHam_conj_eq hg hMR hsx hconj)

/-- No finite-support Pauli unitary with Pauli-$X$ part supported in `lpWindow M ×ˢ lpWindow M`
can conjugate `z2FractonDefectHam i j R g` to `z2FractonDefectHam i' j' R g` (`(i, j) ≠ (i', j')`,
`g ≠ 0`). -/
theorem no_finitePauli_z2FractonDefectHam_move {M R : ℕ} {i j i' j' : ℤ} {g : ℝ}
    (hg : g ≠ 0) (hMR : M + 1 ≤ R) (hi : i ∈ lpWindow (M + 1)) (hj : j ∈ lpWindow (M + 1))
    (hne : (i, j) ≠ (i', j')) :
    ¬ ∃ sx sz : Finset (ℤ × ℤ), (∀ p ∈ sx, p ∈ lpWindow M ×ˢ lpWindow M) ∧
      Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
        (lpPauliXProd sx * lpPauliZProdUnitary sz) (z2FractonDefectHam i j R g) =
        z2FractonDefectHam i' j' R g := by
  rintro ⟨sx, sz, hsx, hconj⟩
  exact no_z2BoxSupported_plaquetteMap_fracton hi hj hne
    (z2BoxSupported_plaquetteMap_of_z2SignedHam_conj_eq hg hMR hsx hconj)

end MobilityAndLocalityObstructions

section DefectFusionRules

/-- Vertical dipole fusion of two fracton membranes into a horizontal $\eta$-defect string:
$\widehat{f}_{i, j - 1} \widehat{f}_{i, j} = \widehat{\eta}^{\mathrm{row}}_{i, j}$ (L672). -/
theorem z2FractonMembrane_mul_row (i j : ℤ) :
    z2FractonMembrane i (j - 1) * z2FractonMembrane i j = z2EtaRowHalfString i j := by
  rw [z2FractonMembrane_def, z2FractonMembrane_def, z2EtaRowHalfString_def, lpPauliXSetUnitary_mul]
  congr 1; ext ⟨x, y⟩; simp only [Set.mem_symmDiff, Set.mem_ofPred_eq]; omega

/-- Horizontal dipole fusion of two fracton membranes into a vertical $\eta$-defect string:
$\widehat{f}_{i - 1, j} \widehat{f}_{i, j} = \widehat{\eta}^{\mathrm{col}}_{i, j}$ (L672). -/
theorem z2FractonMembrane_mul_col (i j : ℤ) :
    z2FractonMembrane (i - 1) j * z2FractonMembrane i j = z2EtaColHalfString i j := by
  rw [z2FractonMembrane_def, z2FractonMembrane_def, z2EtaColHalfString_def, lpPauliXSetUnitary_mul]
  congr 1; ext ⟨x, y⟩; simp only [Set.mem_symmDiff, Set.mem_ofPred_eq]; omega

@[simp] theorem z2FractonMembrane_mul_self (i j : ℤ) :
    z2FractonMembrane i j * z2FractonMembrane i j = 1 := by
  rw [z2FractonMembrane_def, lpPauliXSetUnitary_mul_self]

@[simp] theorem z2EtaRowHalfString_mul_self (i j : ℤ) :
    z2EtaRowHalfString i j * z2EtaRowHalfString i j = 1 := by
  rw [z2EtaRowHalfString_def, lpPauliXSetUnitary_mul_self]

@[simp] theorem z2EtaColHalfString_mul_self (i j : ℤ) :
    z2EtaColHalfString i j * z2EtaColHalfString i j = 1 := by
  rw [z2EtaColHalfString_def, lpPauliXSetUnitary_mul_self]

@[simp] theorem z2EtaRowLine_mul_self (j : ℤ) :
    z2EtaRowLine j * z2EtaRowLine j = 1 := by
  rw [z2EtaRowLine_def, lpPauliXSetUnitary_mul_self]

@[simp] theorem z2EtaColLine_mul_self (i : ℤ) :
    z2EtaColLine i * z2EtaColLine i = 1 := by
  rw [z2EtaColLine_def, lpPauliXSetUnitary_mul_self]

/-- Hamiltonian realization of $f_{i, j - 1} \times f_{i, j} = \eta^{\mathrm{row}}_{i, j}$. -/
theorem conjStarAlgAut_z2FractonMembrane_row_fusion_z2LocalHam (i j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2FractonMembrane i (j - 1) * z2FractonMembrane i j) (z2LocalHam R g) =
      z2EtaRowDefectHam i j R g := by
  rw [z2FractonMembrane_mul_row, conjStarAlgAut_z2EtaRowHalfString_z2LocalHam]

/-- Hamiltonian realization of $f_{i - 1, j} \times f_{i, j} = \eta^{\mathrm{col}}_{i, j}$. -/
theorem conjStarAlgAut_z2FractonMembrane_col_fusion_z2LocalHam (i j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2FractonMembrane (i - 1) j * z2FractonMembrane i j) (z2LocalHam R g) =
      z2EtaColDefectHam i j R g := by
  rw [z2FractonMembrane_mul_col, conjStarAlgAut_z2EtaColHalfString_z2LocalHam]

/-- Hamiltonian realization of self-fusion $f_{i, j} \times f_{i, j} = 1$ (L687). -/
theorem conjStarAlgAut_z2FractonMembrane_self_fusion_z2LocalHam (i j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2FractonMembrane i j * z2FractonMembrane i j) (z2LocalHam R g) = z2LocalHam R g := by
  rw [z2FractonMembrane_mul_self, map_one]; rfl

/-- Fusing $\widehat{f}_{i, j - 1}$ onto `z2FractonDefectHam i j R g` produces
`z2EtaRowDefectHam i j R g`. -/
theorem conjStarAlgAut_z2FractonMembrane_z2FractonDefectHam_row (i j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2FractonMembrane i (j - 1)) (z2FractonDefectHam i j R g) =
      z2EtaRowDefectHam i j R g := by
  rw [← conjStarAlgAut_z2FractonMembrane_z2LocalHam i j R g, ← lpConj_mul]
  exact conjStarAlgAut_z2FractonMembrane_row_fusion_z2LocalHam i j R g

/-- Fusing $\widehat{f}_{i - 1, j}$ onto `z2FractonDefectHam i j R g` produces
`z2EtaColDefectHam i j R g`. -/
theorem conjStarAlgAut_z2FractonMembrane_z2FractonDefectHam_col (i j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2FractonMembrane (i - 1) j) (z2FractonDefectHam i j R g) =
      z2EtaColDefectHam i j R g := by
  rw [← conjStarAlgAut_z2FractonMembrane_z2LocalHam i j R g, ← lpConj_mul]
  exact conjStarAlgAut_z2FractonMembrane_col_fusion_z2LocalHam i j R g

/-- Fusing $\widehat{f}_{i, j}$ onto `z2FractonDefectHam i j R g` recovers `z2LocalHam R g`. -/
theorem conjStarAlgAut_z2FractonMembrane_z2FractonDefectHam_self (i j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2FractonMembrane i j) (z2FractonDefectHam i j R g) = z2LocalHam R g := by
  rw [← conjStarAlgAut_z2FractonMembrane_z2LocalHam i j R g, ← lpConj_mul]
  exact conjStarAlgAut_z2FractonMembrane_self_fusion_z2LocalHam i j R g

/-- Self-fusion $\eta^{\mathrm{row}} \times \eta^{\mathrm{row}} = 1$ at the Hamiltonian level
(L689). -/
theorem conjStarAlgAut_z2EtaRowHalfString_z2EtaRowDefectHam (i j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2EtaRowHalfString i j) (z2EtaRowDefectHam i j R g) = z2LocalHam R g := by
  rw [← conjStarAlgAut_z2EtaRowHalfString_z2LocalHam i j R g, ← lpConj_mul,
    z2EtaRowHalfString_mul_self, map_one]; rfl

/-- Self-fusion $\eta^{\mathrm{col}} \times \eta^{\mathrm{col}} = 1$ at the Hamiltonian level
(L689). -/
theorem conjStarAlgAut_z2EtaColHalfString_z2EtaColDefectHam (i j : ℤ) (R : ℕ) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (z2Space →L[ℂ] z2Space)
      (z2EtaColHalfString i j) (z2EtaColDefectHam i j R g) = z2LocalHam R g := by
  rw [← conjStarAlgAut_z2EtaColHalfString_z2LocalHam i j R g, ← lpConj_mul,
    z2EtaColHalfString_mul_self, map_one]; rfl

end DefectFusionRules

end Papers.arxiv_2512_21436

