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

public import Papers.arxiv_2512_21436.CylinderDuality
import Papers.arxiv_2512_21436.PartialGaugingRectangle

/-!
# Infinite-Cylinder Partial Gauging, Dimension Count, and Defect Flip

Formalizes Supplemental Material Sec. III.D (`NEW-PRL.tex` L3798–3972) on `cylPgSpace Lx Sx`:
partial gauging of the strip $0 \le q_x < S_x$ (`cylPartGaugedHam`), local Gauss-law generators
(`cylPartGaussOp`), finite-window gauge-reduced Hilbert-space dimension
(`finrank_range_projFinCylPartGauss`), repaired gauge-invariant matter fields (`cylPgTilX`,
`cylPgTilZ`), projected left–right defect Hamiltonian (`cylHamDR0DLSx`), and the flip unitary
`cylPgUFlipLR` mapping $\mathcal{D}_L \to \mathcal{D}_R$ (`cylHamDR0DRSxHalf`).
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

section InfiniteCylinderPartialGauging

/-- Infinite-cylinder partial-gauged sites: physical `ZMod Lx × ℤ` and ancillas `Fin Sx × ℤ`. -/
abbrev CylPgSite (Lx Sx : ℕ) := (ZMod Lx × ℤ) ⊕ (Fin Sx × ℤ)
/-- Infinite-cylinder partial-gauged Hilbert space `lpQubitSpace (CylPgSite Lx Sx)`. -/
noncomputable abbrev cylPgSpace (Lx Sx : ℕ) := lpQubitSpace (CylPgSite Lx Sx)

variable {Lx Sx : ℕ}

/-- Physical single-site Pauli-$X$ on `cylPgSpace Lx Sx`. -/
noncomputable def cylPgX (q : ZMod Lx × ℤ) : cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx :=
  lpPauliXOp (Sum.inl q)
/-- Physical single-site Pauli-$Z$ on `cylPgSpace Lx Sx`. -/
noncomputable def cylPgZ (q : ZMod Lx × ℤ) : cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx :=
  lpPauliZOp (Sum.inl q)
/-- Strip ancilla Pauli-$X$ on `cylPgSpace Lx Sx`. -/
noncomputable def cylPgAncX (a : Fin Sx × ℤ) : cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx :=
  lpPauliXOp (Sum.inr a)
/-- Strip ancilla Pauli-$Z$ on `cylPgSpace Lx Sx`. -/
noncomputable def cylPgAncZ (a : Fin Sx × ℤ) : cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx :=
  lpPauliZOp (Sum.inr a)
lemma cylPgX_def (q : ZMod Lx × ℤ) : cylPgX (Sx := Sx) q = lpPauliXOp (Sum.inl q) := by rfl
lemma cylPgZ_def (q : ZMod Lx × ℤ) : cylPgZ (Sx := Sx) q = lpPauliZOp (Sum.inl q) := by rfl
lemma cylPgAncX_def (a : Fin Sx × ℤ) : cylPgAncX (Lx := Lx) a = lpPauliXOp (Sum.inr a) := by rfl
lemma cylPgAncZ_def (a : Fin Sx × ℤ) : cylPgAncZ (Lx := Lx) a = lpPauliZOp (Sum.inr a) := by rfl

/-- Four physical corners of plaquette `q` on `CylPgSite Lx Sx`. -/
def cylPgPlaqSupport (q : ZMod Lx × ℤ) : Finset (CylPgSite Lx Sx) :=
  {Sum.inl q, Sum.inl (q + (1, 0)), Sum.inl (q + (0, 1)), Sum.inl (q + (1, 1))}
lemma cylPgPlaqSupport_def (q : ZMod Lx × ℤ) : cylPgPlaqSupport (Sx := Sx) q =
    {Sum.inl q, Sum.inl (q + (1, 0)), Sum.inl (q + (0, 1)), Sum.inl (q + (1, 1))} := by rfl

/-- Bare four-body plaquette $B_q$ on `cylPgSpace Lx Sx`. -/
noncomputable def cylPgBarePlaquette (q : ZMod Lx × ℤ) :
    cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx := lpPauliZProdOp (cylPgPlaqSupport q)
lemma cylPgBarePlaquette_def (q : ZMod Lx × ℤ) :
    cylPgBarePlaquette (Sx := Sx) q = lpPauliZProdOp (cylPgPlaqSupport q) := by rfl

/-- Windowed partial-gauged cylinder Hamiltonian $H^{S_x}_{\mathrm{partial\,gauged}, c}$
(Eq. `eqn:cylinder_hamiltonian_xm_full_gauged`, L3916–3918) on `lpWindow R`. -/
noncomputable def cylPartGaugedHam (R : ℕ) (g : ℝ) : cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx :=
  (∑ k : Fin Sx, ∑ j ∈ lpWindow R, ((g⁻¹ : ℂ) • (cylPgBarePlaquette ((k.1 : ZMod Lx), j) *
      cylPgAncX (k, j)) + (g : ℂ) • cylPgX ((k.1 : ZMod Lx), j))) +
    (∑ k ∈ Finset.Ico Sx Lx, ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • cylPgBarePlaquette ((k : ZMod Lx), j) + (g : ℂ) • cylPgX ((k : ZMod Lx), j)))
lemma cylPartGaugedHam_def (R : ℕ) (g : ℝ) : cylPartGaugedHam (Lx := Lx) (Sx := Sx) R g =
    (∑ k : Fin Sx, ∑ j ∈ lpWindow R, ((g⁻¹ : ℂ) • (cylPgBarePlaquette ((k.1 : ZMod Lx), j) *
      cylPgAncX (k, j)) + (g : ℂ) • cylPgX ((k.1 : ZMod Lx), j))) +
    (∑ k ∈ Finset.Ico Sx Lx, ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • cylPgBarePlaquette ((k : ZMod Lx), j) +
        (g : ℂ) • cylPgX ((k : ZMod Lx), j))) := by rfl

/-- Local Gauss-law generator $G_{(k,j)}$ for $1 \le k < S_x$ and $j \in \mathbb{Z}$
(Eq. `eqn:xm_cylinder_partial_gauge_sectors`, L3924). -/
noncomputable def cylPartGaussOp (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < Sx) (j : ℤ) :
    cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx :=
  cylPgX ((k : ZMod Lx), j) * cylPgAncZ (⟨k, hk2⟩, j) * cylPgAncZ (⟨k - 1, by omega⟩, j) *
    cylPgAncZ (⟨k - 1, by omega⟩, j - 1) * cylPgAncZ (⟨k, hk2⟩, j - 1)
lemma cylPartGaussOp_def (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < Sx) (j : ℤ) :
    cylPartGaussOp (Lx := Lx) k hk1 hk2 j = cylPgX ((k : ZMod Lx), j) *
      cylPgAncZ (⟨k, hk2⟩, j) * cylPgAncZ (⟨k - 1, by omega⟩, j) *
      cylPgAncZ (⟨k - 1, by omega⟩, j - 1) * cylPgAncZ (⟨k, hk2⟩, j - 1) := by rfl

private lemma lpZProd_mul_lpXProd {Λ : Type*} [DecidableEq Λ] (sx sz : Finset Λ) :
    lpPauliZProdOp sz * lpPauliXProdOp sx =
      ((-1 : ℂ) ^ (sx ∩ sz).card) • (lpPauliXProdOp sx * lpPauliZProdOp sz) := by
  have hc := congr_arg (((-1 : ℂ) ^ (sx ∩ sz).card) • ·)
    (lpPauliXProdOp_mul_lpPauliZProdOp_comm sx sz)
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at hc
  exact hc.symm
private lemma lpZProd_mul_lpXProd_of_disjoint {Λ : Type*} [DecidableEq Λ] {sx sz : Finset Λ}
    (h : sx ∩ sz = ∅) : lpPauliZProdOp sz * lpPauliXProdOp sx =
      lpPauliXProdOp sx * lpPauliZProdOp sz := by simpa [h] using lpZProd_mul_lpXProd sx sz
private lemma lpCommute_pauliWord {Λ : Type*} [DecidableEq Λ] {sx₁ sz₁ sx₂ sz₂ : Finset Λ}
    (h12 : (sx₁ ∩ sz₂).card = (sx₂ ∩ sz₁).card) : Commute
      (lpPauliXProdOp sx₁ * lpPauliZProdOp sz₁) (lpPauliXProdOp sx₂ * lpPauliZProdOp sz₂) := by
  have hs (a b c d : Finset Λ) : (lpPauliXProdOp a * lpPauliZProdOp b) * (lpPauliXProdOp c *
      lpPauliZProdOp d) = ((-1 : ℂ) ^ (c ∩ b).card) • ((lpPauliXProdOp a * lpPauliXProdOp c) *
      (lpPauliZProdOp b * lpPauliZProdOp d)) := by
    rw [mul_assoc, ← mul_assoc (lpPauliZProdOp b), lpZProd_mul_lpXProd]; simp [mul_assoc]
  rw [Commute, SemiconjBy, hs, hs, lpPauliXProdOp_comm sx₁ sx₂, lpPauliZProdOp_comm sz₁ sz₂, h12]
private lemma lpPauliWord_mul_self {Λ : Type*} [DecidableEq Λ] {sx sz : Finset Λ}
    (hdisj : sx ∩ sz = ∅) :
    (lpPauliXProdOp sx * lpPauliZProdOp sz) * (lpPauliXProdOp sx * lpPauliZProdOp sz) = 1 := by
  rw [mul_assoc, ← mul_assoc (lpPauliZProdOp sz), lpZProd_mul_lpXProd_of_disjoint hdisj]
  simp only [← mul_assoc, lpPauliXProdOp_mul_self, one_mul, lpPauliZProdOp_mul_self]
private lemma lpZProd_two_distinct {Λ : Type*} [DecidableEq Λ] {a b : Λ} (hab : a ≠ b) :
    lpPauliZProdOp {a, b} = lpPauliZOp a * lpPauliZOp b := by
  rw [← lpPauliZProdOp_singleton, ← lpPauliZProdOp_singleton, lpPauliZProdOp_mul]
  congr 1; ext s; by_cases ha : s = a <;> simp [Finset.mem_symmDiff, ha, hab]
private lemma lpZProd_four_distinct {Λ : Type*} [DecidableEq Λ] {a b c d : Λ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    lpPauliZProdOp {a, b, c, d} = lpPauliZOp a * lpPauliZOp b * lpPauliZOp c * lpPauliZOp d := by
  simp only [← lpPauliZProdOp_singleton, lpPauliZProdOp_mul]
  congr 1; ext s; by_cases ha : s = a <;> by_cases hb : s = b <;> by_cases hc : s = c <;>
    by_cases hd : s = d <;> simp_all [Finset.mem_symmDiff]
private lemma card_singleton_inter {α : Type*} [DecidableEq α] (x : α) (S : Finset α) :
    ({x} ∩ S).card = if x ∈ S then 1 else 0 := by
  by_cases h : x ∈ S <;> simp [Finset.singleton_inter_of_notMem, h]
private lemma cylPartGaussOp_eq_pauliWord (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < Sx) (j : ℤ) :
    cylPartGaussOp (Lx := Lx) k hk1 hk2 j = lpPauliXProdOp {Sum.inl ((k : ZMod Lx), j)} *
      lpPauliZProdOp {Sum.inr (⟨k, hk2⟩, j), Sum.inr (⟨k - 1, by omega⟩, j),
        Sum.inr (⟨k - 1, by omega⟩, j - 1), Sum.inr (⟨k, hk2⟩, j - 1)} := by
  rw [cylPartGaussOp_def, cylPgX_def, ← lpPauliXProdOp_singleton]; simp only [cylPgAncZ_def]
  rw [lpZProd_four_distinct]; · simp only [mul_assoc]
  all_goals (intro h; simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h; omega)

/-- Each `cylPartGaussOp` is an involution (`G_{(k,j)}^2 = 1`). -/
lemma cylPartGaussOp_mul_self (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < Sx) (j : ℤ) :
    cylPartGaussOp (Lx := Lx) k hk1 hk2 j * cylPartGaussOp k hk1 hk2 j = 1 := by
  rw [cylPartGaussOp_eq_pauliWord]; exact lpPauliWord_mul_self (by ext s; simp)
/-- All local Gauss-law generators `cylPartGaussOp` pairwise commute. -/
lemma cylPartGaussOp_comm (k₁ : ℕ) (hk1₁ : 1 ≤ k₁) (hk2₁ : k₁ < Sx) (j₁ : ℤ)
    (k₂ : ℕ) (hk1₂ : 1 ≤ k₂) (hk2₂ : k₂ < Sx) (j₂ : ℤ) : Commute
      (cylPartGaussOp (Lx := Lx) k₁ hk1₁ hk2₁ j₁) (cylPartGaussOp k₂ hk1₂ hk2₂ j₂) := by
  rw [cylPartGaussOp_eq_pauliWord, cylPartGaussOp_eq_pauliWord]
  exact lpCommute_pauliWord (by simp)

private lemma cylPg_zmod_natCast_eq_iff (Lx : ℕ) {a b : ℕ} (ha : a < Lx) (hb : b < Lx) :
    ((a : ZMod Lx) = (b : ZMod Lx)) ↔ a = b :=
  ⟨fun h ↦ by have hv := congr_arg ZMod.val h
              rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv,
   fun h ↦ congrArg Nat.cast h⟩
private lemma cylPg_mem_ancFour_iff {m k : ℕ} (hm : m < Sx) (hk1 : 1 ≤ k) (hk2 : k < Sx)
    (y j : ℤ) : Sum.inr (⟨m, hm⟩, y) ∈ ({Sum.inr (⟨k, hk2⟩, j),
      Sum.inr (⟨k - 1, by omega⟩, j), Sum.inr (⟨k - 1, by omega⟩, j - 1),
      Sum.inr (⟨k, hk2⟩, j - 1)} : Finset (CylPgSite Lx Sx)) ↔
      (m = k ∨ m = k - 1) ∧ (y = j ∨ y = j - 1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq]
  omega
private lemma cylPg_plaq_gauss_inter_card_eq (hSxLx : Sx < Lx) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k < Sx) (j : ℤ) {m : ℕ} (hm : m < Sx) (y : ℤ) :
    (({Sum.inr (⟨m, hm⟩, y)} : Finset (CylPgSite Lx Sx)) ∩
        {Sum.inr (⟨k, hk2⟩, j), Sum.inr (⟨k - 1, by omega⟩, j),
          Sum.inr (⟨k - 1, by omega⟩, j - 1), Sum.inr (⟨k, hk2⟩, j - 1)}).card =
      (({Sum.inl ((k : ZMod Lx), j)} : Finset (CylPgSite Lx Sx)) ∩
        cylPgPlaqSupport (Lx := Lx) (Sx := Sx) ((m : ZMod Lx), y)).card := by
  have hm1_eq : ((k : ZMod Lx) = (m : ZMod Lx) + 1) ↔ k = m + 1 := by
    rw [show (m : ZMod Lx) + 1 = ((m + 1 : ℕ) : ZMod Lx) by push_cast; ring]
    exact cylPg_zmod_natCast_eq_iff Lx (a := k) (b := m + 1) (by omega) (by omega)
  have hplaq : Sum.inl ((k : ZMod Lx), j) ∈ cylPgPlaqSupport (Lx := Lx) (Sx := Sx)
      ((m : ZMod Lx), y) ↔ (m = k ∨ m = k - 1) ∧ (y = j ∨ y = j - 1) := by
    simp only [cylPgPlaqSupport_def, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
      Prod.mk_add_mk, add_zero, Prod.mk.injEq,
      cylPg_zmod_natCast_eq_iff Lx (a := k) (b := m) (by omega) (by omega), hm1_eq]; omega
  simp only [card_singleton_inter, cylPg_mem_ancFour_iff hm hk1 hk2 y j, hplaq]

/-- Every local Gauss-law generator `cylPartGaussOp` commutes with `cylPartGaugedHam`. -/
lemma cylPartGaussOp_comm_cylPartGaugedHam (hSxLx : Sx < Lx)
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < Sx) (j : ℤ) (R : ℕ) (g : ℝ) :
    Commute (cylPartGaussOp (Lx := Lx) k hk1 hk2 j) (cylPartGaugedHam R g) := by
  have hX (q : ZMod Lx × ℤ) : Commute (cylPartGaussOp (Lx := Lx) k hk1 hk2 j) (cylPgX q) := by
    rw [cylPartGaussOp_eq_pauliWord, cylPgX_def, ← lpPauliXProdOp_singleton,
      ← mul_one (lpPauliXProdOp {Sum.inl q}), ← lpPauliZProdOp_empty (Λ := CylPgSite Lx Sx)]
    exact lpCommute_pauliWord (by simp)
  rw [cylPartGaugedHam_def]; refine Commute.add_right
    (Commute.sum_right _ _ _ fun m _ ↦ Commute.sum_right _ _ _ fun y _ ↦
      ((?_ : Commute _ _).smul_right _).add_right ((hX _).smul_right _))
    (Commute.sum_right _ _ _ fun m hm ↦ Commute.sum_right _ _ _ fun y _ ↦
      ((?_ : Commute _ _).smul_right _).add_right ((hX _).smul_right _))
  · rw [cylPartGaussOp_eq_pauliWord, cylPgBarePlaquette_def, cylPgAncX_def,
      ← lpPauliXProdOp_singleton,
      lpZProd_mul_lpXProd_of_disjoint (by ext s; simp [cylPgPlaqSupport_def])]
    exact lpCommute_pauliWord (cylPg_plaq_gauss_inter_card_eq hSxLx hk1 hk2 j m.2 y).symm
  · rw [Finset.mem_Ico] at hm; rw [cylPartGaussOp_eq_pauliWord, cylPgBarePlaquette_def]
    conv_rhs => rw [← one_mul (lpPauliZProdOp _), ← lpPauliXProdOp_empty (Λ := CylPgSite Lx Sx)]
    refine lpCommute_pauliWord ?_; rw [Finset.singleton_inter_of_notMem fun hn ↦ ?_]; · simp
    · have hne (n : ℕ) (hn1 : Sx ≤ n) (hn2 : n ≤ Lx) : (k : ZMod Lx) ≠ (n : ZMod Lx) := fun h ↦ by
        have hv := congr_arg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast] at hv
        rcases lt_or_eq_of_le hn2 with hlt | rfl <;>
          [rw [Nat.mod_eq_of_lt hlt] at hv; rw [Nat.mod_self] at hv] <;> omega
      simp only [cylPgPlaqSupport_def, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        Prod.mk_add_mk, add_zero, Prod.mk.injEq,
        show (m : ZMod Lx) + 1 = ((m + 1 : ℕ) : ZMod Lx) by push_cast; ring] at hn
      rcases hn with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact hne _ (by omega) (by omega) h

end InfiniteCylinderPartialGauging

section FiniteWindowDimensionCount

/-- Finite-window partial-gauged Hilbert space $\mathcal{H}^{\mathrm{partial\,gauged}}_{c, R}$
with $L_x (2R + 1)$ physical qubits and $S_x (2R + 1)$ ancilla qubits. -/
abbrev CylPgFinSpace (Lx Sx R : ℕ) := QubitSpace (Lx * (2 * R + 1) + Sx * (2 * R + 1))
/-- Canonical equivalence `(ZMod Lx × Fin (2*R+1)) ⊕ (Fin Sx × Fin (2*R+1)) ≃ Fin (...)`. -/
def cylPgFinEquiv (Lx Sx R : ℕ) [NeZero Lx] :
    ((ZMod Lx × Fin (2 * R + 1)) ⊕ (Fin Sx × Fin (2 * R + 1))) ≃
      Fin (Lx * (2 * R + 1) + Sx * (2 * R + 1)) :=
  (Equiv.sumCongr ((Equiv.prodCongr (zmodEquivFin Lx) (Equiv.refl _)).trans finProdFinEquiv)
    finProdFinEquiv).trans finSumFinEquiv
/-- Physical qubit index in `CylPgFinSpace Lx Sx R`. -/
def cylPgFinPhysIdx {Lx Sx R : ℕ} [NeZero Lx] (q : ZMod Lx × Fin (2 * R + 1)) :
    Fin (Lx * (2 * R + 1) + Sx * (2 * R + 1)) := cylPgFinEquiv Lx Sx R (Sum.inl q)
/-- Ancilla qubit index in `CylPgFinSpace Lx Sx R`. -/
def cylPgFinAncIdx {Lx Sx R : ℕ} [NeZero Lx] (a : Fin Sx × Fin (2 * R + 1)) :
    Fin (Lx * (2 * R + 1) + Sx * (2 * R + 1)) := cylPgFinEquiv Lx Sx R (Sum.inr a)
lemma cylPgFinPhysIdx_injective (Lx Sx R : ℕ) [NeZero Lx] :
    Function.Injective (cylPgFinPhysIdx (Lx := Lx) (Sx := Sx) (R := R)) :=
  (cylPgFinEquiv Lx Sx R).injective.comp Sum.inl_injective
lemma cylPgFinPhysIdx_ne_ancIdx {Lx Sx R : ℕ} [NeZero Lx]
    (q : ZMod Lx × Fin (2 * R + 1)) (a : Fin Sx × Fin (2 * R + 1)) :
    cylPgFinPhysIdx q ≠ cylPgFinAncIdx a := fun h ↦ by cases (cylPgFinEquiv Lx Sx R).injective h

/-- Finite-window Gauss-law operator $G_{(k, y)}$ on `CylPgFinSpace Lx Sx R` for $1 \le k < S_x$
and $y \in \mathrm{Fin}(2R + 1)$ (SM III.D, L3924–3930). -/
def finCylPartGaussOp (Lx Sx R : ℕ) [NeZero Lx] (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < Sx)
    (y : Fin (2 * R + 1)) : CylPgFinSpace Lx Sx R →ₗ[ℂ] CylPgFinSpace Lx Sx R :=
  pauliXOp (cylPgFinPhysIdx ((k : ZMod Lx), y)) * pauliZOp (cylPgFinAncIdx (⟨k, hk2⟩, y)) *
    pauliZOp (cylPgFinAncIdx (⟨k - 1, by omega⟩, y)) *
    pauliZOp (cylPgFinAncIdx (⟨k - 1, by omega⟩, y - 1)) *
    pauliZOp (cylPgFinAncIdx (⟨k, hk2⟩, y - 1))
private lemma finCylPartGaussOp_eq_pauli (Lx Sx R : ℕ) [NeZero Lx]
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < Sx) (y : Fin (2 * R + 1)) :
    finCylPartGaussOp Lx Sx R k hk1 hk2 y = pauliXOp (cylPgFinPhysIdx ((k : ZMod Lx), y)) *
      pauliZProd (symmDiff (symmDiff ({cylPgFinAncIdx (⟨k, hk2⟩, y)} : Finset _)
          {cylPgFinAncIdx (⟨k - 1, by omega⟩, y)})
        (symmDiff ({cylPgFinAncIdx (⟨k - 1, by omega⟩, y - 1)} : Finset _)
          {cylPgFinAncIdx (⟨k, hk2⟩, y - 1)})) := by
  simp only [finCylPartGaussOp, mul_assoc]; congr 1
  simp only [← pauliZProd_singleton, ← pauliZProd_mul, mul_assoc]
private lemma finCylPartGaussOp_comm (Lx Sx R : ℕ) [NeZero Lx]
    {k₁ k₂ : ℕ} (hk1₁ : 1 ≤ k₁) (hk2₁ : k₁ < Sx) (y₁ : Fin (2 * R + 1))
    (hk1₂ : 1 ≤ k₂) (hk2₂ : k₂ < Sx) (y₂ : Fin (2 * R + 1)) :
    Commute (finCylPartGaussOp Lx Sx R k₁ hk1₁ hk2₁ y₁)
      (finCylPartGaussOp Lx Sx R k₂ hk1₂ hk2₂ y₂) := by
  rw [finCylPartGaussOp, finCylPartGaussOp]
  apply pauliX_fourZ_comm <;> exact (cylPgFinPhysIdx_ne_ancIdx _ _).symm

/-- Finite-window gauge-sector projector $\widehat P_{G, R}$ onto $G_{(k,y)} = +1$ for
$1 \le k < S_x$, $y \in \mathrm{Fin}(2R + 1)$ (L3930). -/
noncomputable def projFinCylPartGauss (Lx Sx R : ℕ) [NeZero Lx] :
    CylPgFinSpace Lx Sx R →ₗ[ℂ] CylPgFinSpace Lx Sx R :=
  ((Finset.Ico 1 Sx).attach ×ˢ (Finset.univ : Finset (Fin (2 * R + 1)))).noncommProd
    (fun v ↦ (1 / 2 : ℂ) • (1 + finCylPartGaussOp Lx Sx R v.1.1
      (Finset.mem_Ico.mp v.1.2).1 (Finset.mem_Ico.mp v.1.2).2 v.2))
    (fun _ _ _ _ _ ↦ commute_half_one_add (finCylPartGaussOp_comm Lx Sx R _ _ _ _ _ _))

/-- **Cylinder Partial-Gauging Hilbert-Space Dimension**
(Eq. `eqn:ancilla_site_number_calc_xm_cyl_partial_gauging`, L3930): projecting onto the
$(S_x - 1)(2R + 1)$ Gauss laws leaves dimension $2^{(L_x + 1)(2R + 1)}$, i.e., one extra
$\mathbb{C}^2$ ancilla per row $q_y \in [-R, R]$. -/
theorem finrank_range_projFinCylPartGauss {Lx Sx R : ℕ} [NeZero Lx]
    (hSx : 1 ≤ Sx) (hSxLx : Sx ≤ Lx) :
    Module.finrank ℂ (LinearMap.range (projFinCylPartGauss Lx Sx R)) =
      2 ^ ((Lx + 1) * (2 * R + 1)) := by
  classical
  let V := (Finset.Ico 1 Sx).attach ×ˢ (Finset.univ : Finset (Fin (2 * R + 1)))
  let physFn : {k : ℕ // k ∈ Finset.Ico 1 Sx} × Fin (2 * R + 1) →
      Fin (Lx * (2 * R + 1) + Sx * (2 * R + 1)) :=
    fun v ↦ cylPgFinPhysIdx (Sx := Sx) ((v.1.1 : ZMod Lx), v.2)
  let ancFn : {k : ℕ // k ∈ Finset.Ico 1 Sx} × Fin (2 * R + 1) →
      Finset (Fin (Lx * (2 * R + 1) + Sx * (2 * R + 1))) := fun v ↦
    let hk := Nat.lt_of_le_of_lt (Nat.sub_le v.1.1 1) (Finset.mem_Ico.mp v.1.2).2
    symmDiff (symmDiff ({cylPgFinAncIdx (Lx := Lx) (⟨v.1.1, (Finset.mem_Ico.mp v.1.2).2⟩, v.2)} :
          Finset _)
        {cylPgFinAncIdx (Lx := Lx) (⟨v.1.1 - 1, hk⟩, v.2)})
      (symmDiff ({cylPgFinAncIdx (Lx := Lx) (⟨v.1.1 - 1, hk⟩, v.2 - 1)} : Finset _)
        {cylPgFinAncIdx (Lx := Lx) (⟨v.1.1, (Finset.mem_Ico.mp v.1.2).2⟩, v.2 - 1)})
  have hinj : Set.InjOn physFn V := fun ⟨⟨k₁, hk₁⟩, y₁⟩ _ ⟨⟨k₂, hk₂⟩, y₂⟩ _ h ↦ by
    have hp := Prod.mk.inj ((cylPgFinPhysIdx_injective Lx Sx R) h); rw [Finset.mem_Ico] at hk₁ hk₂
    obtain rfl : k₁ = k₂ := (cylPg_zmod_natCast_eq_iff Lx (by omega) (by omega)).mp hp.1
    exact Prod.ext (Subtype.ext rfl) hp.2
  have hdisj : ∀ v ∈ V, ∀ u ∈ V, physFn v ∉ ancFn u := fun v _ u _ hm ↦ by
    rcases Finset.mem_symmDiff.mp hm with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases Finset.mem_symmDiff.mp h1 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [Finset.mem_singleton] at h2 <;> exact cylPgFinPhysIdx_ne_ancIdx _ _ h2
  have hcomm : (↑V : Set _).Pairwise (Function.onFun Commute
      (fun v ↦ (1 / 2 : ℂ) • (1 + pauliXOp (physFn v) * pauliZProd (ancFn v)))) :=
    fun v₁ _ v₂ _ _ ↦ commute_half_one_add (by
      rw [← finCylPartGaussOp_eq_pauli Lx Sx R v₁.1.1 (Finset.mem_Ico.mp v₁.1.2).1
          (Finset.mem_Ico.mp v₁.1.2).2 v₁.2,
        ← finCylPartGaussOp_eq_pauli Lx Sx R v₂.1.1 (Finset.mem_Ico.mp v₂.1.2).1
          (Finset.mem_Ico.mp v₂.1.2).2 v₂.2]
      exact finCylPartGaussOp_comm Lx Sx R _ _ _ _ _ _)
  have heq : projFinCylPartGauss Lx Sx R = V.noncommProd
      (fun v ↦ (1 / 2 : ℂ) • (1 + pauliXOp (physFn v) * pauliZProd (ancFn v))) hcomm :=
    Finset.noncommProd_congr rfl (fun v _ ↦ by rw [finCylPartGaussOp_eq_pauli]) _
  rw [heq, finrank_range_gaussProj V physFn ancFn hinj hdisj hcomm,
    show V.card = (Sx - 1) * (2 * R + 1) by simp [V, Finset.card_product, Nat.card_Ico]]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hSx
  congr 1; simp only [add_tsub_cancel_right]; ring_nf; omega

end FiniteWindowDimensionCount

section RepairedGaugeInvariantOperators

variable {Lx Sx : ℕ}

/-- Repaired gauge-invariant dressed $\tilde X_{\overline{(k, j)}}$ on `cylPgSpace Lx Sx`
(Eq. `eqn:gauge_invariant_matter_fields_xm_cyl_p.g`, L3935–3939, with right boundary at
$q_x = S_x - 1$). -/
noncomputable def cylPgTilX (k : ℕ) (hk : k < Sx) (j : ℤ) :
    cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx :=
  if k = 0 then cylPgZ (1, j) * cylPgZ (1, j + 1) * cylPgAncX (⟨k, hk⟩, j)
  else if k = Sx - 1 then cylPgZ (((Sx - 1 : ℕ) : ZMod Lx), j) *
    cylPgZ (((Sx - 1 : ℕ) : ZMod Lx), j + 1) * cylPgAncX (⟨k, hk⟩, j)
  else cylPgBarePlaquette ((k : ZMod Lx), j) * cylPgAncX (⟨k, hk⟩, j)
lemma cylPgTilX_def (k : ℕ) (hk : k < Sx) (j : ℤ) : cylPgTilX (Lx := Lx) k hk j =
    if k = 0 then cylPgZ (1, j) * cylPgZ (1, j + 1) * cylPgAncX (⟨k, hk⟩, j)
    else if k = Sx - 1 then cylPgZ (((Sx - 1 : ℕ) : ZMod Lx), j) *
      cylPgZ (((Sx - 1 : ℕ) : ZMod Lx), j + 1) * cylPgAncX (⟨k, hk⟩, j)
    else cylPgBarePlaquette ((k : ZMod Lx), j) * cylPgAncX (⟨k, hk⟩, j) := by rfl

/-- Gauge-invariant dressed $\tilde Z_{\overline{(k, j)}} = \sigma^z_{\overline{(k, j)}}$
on `cylPgSpace Lx Sx`. -/
noncomputable def cylPgTilZ (k : ℕ) (hk : k < Sx) (j : ℤ) :
    cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx := cylPgAncZ (⟨k, hk⟩, j)
lemma cylPgTilZ_def (k : ℕ) (hk : k < Sx) (j : ℤ) :
    cylPgTilZ (Lx := Lx) k hk j = cylPgAncZ (⟨k, hk⟩, j) := by rfl

private def cylPgTilXPhysZSupport (k : ℕ) (j : ℤ) : Finset (ZMod Lx × ℤ) :=
  if k = 0 then {(1, j), (1, j + 1)}
  else if k = Sx - 1 then {(((Sx - 1 : ℕ) : ZMod Lx), j), (((Sx - 1 : ℕ) : ZMod Lx), j + 1)}
  else {((k : ZMod Lx), j), ((k : ZMod Lx) + 1, j), ((k : ZMod Lx), j + 1),
    ((k : ZMod Lx) + 1, j + 1)}
private lemma cylPgTilX_eq_pauliWord (k : ℕ) (hk : k < Sx) (j : ℤ) :
    cylPgTilX (Lx := Lx) k hk j = lpPauliXProdOp {Sum.inr (⟨k, hk⟩, j)} *
      lpPauliZProdOp ((cylPgTilXPhysZSupport (Lx := Lx) (Sx := Sx) k j).image Sum.inl) := by
  have hp (x : ZMod Lx) : cylPgZ (Lx := Lx) (Sx := Sx) (x, j) * cylPgZ (x, j + 1) *
      cylPgAncX (⟨k, hk⟩, j) = lpPauliXProdOp {Sum.inr (⟨k, hk⟩, j)} *
      lpPauliZProdOp (({(x, j), (x, j + 1)} : Finset (ZMod Lx × ℤ)).image Sum.inl) := by
    rw [cylPgZ_def, cylPgZ_def, cylPgAncX_def, ← lpPauliXProdOp_singleton, Finset.image_insert,
      Finset.image_singleton, ← lpZProd_two_distinct (by simp),
      lpZProd_mul_lpXProd_of_disjoint (by ext s; simp)]
  rw [cylPgTilX_def, cylPgTilXPhysZSupport]; split_ifs with h0 hS
  · exact hp 1
  · exact hp ((Sx - 1 : ℕ) : ZMod Lx)
  · rw [cylPgBarePlaquette_def, cylPgAncX_def, ← lpPauliXProdOp_singleton,
      lpZProd_mul_lpXProd_of_disjoint (by ext s; simp [cylPgPlaqSupport_def])]
    congr 2; ext s; simp [cylPgPlaqSupport_def, Prod.mk_add_mk]

lemma cylPgTilX_mul_self (k : ℕ) (hk : k < Sx) (j : ℤ) :
    cylPgTilX (Lx := Lx) k hk j * cylPgTilX k hk j = 1 := by
  rw [cylPgTilX_eq_pauliWord]; exact lpPauliWord_mul_self (by ext s; simp)
lemma cylPgTilZ_mul_self (k : ℕ) (hk : k < Sx) (j : ℤ) :
    cylPgTilZ (Lx := Lx) k hk j * cylPgTilZ k hk j = 1 := by
  rw [cylPgTilZ_def, cylPgAncZ_def, lpPauliZOp_mul_self]
lemma cylPgTilX_comm (k₁ : ℕ) (hk₁ : k₁ < Sx) (j₁ : ℤ) (k₂ : ℕ) (hk₂ : k₂ < Sx) (j₂ : ℤ) :
    Commute (cylPgTilX (Lx := Lx) k₁ hk₁ j₁) (cylPgTilX k₂ hk₂ j₂) := by
  rw [cylPgTilX_eq_pauliWord, cylPgTilX_eq_pauliWord]; exact lpCommute_pauliWord (by simp)
lemma cylPgTilZ_comm (k₁ : ℕ) (hk₁ : k₁ < Sx) (j₁ : ℤ) (k₂ : ℕ) (hk₂ : k₂ < Sx) (j₂ : ℤ) :
    Commute (cylPgTilZ (Lx := Lx) k₁ hk₁ j₁) (cylPgTilZ k₂ hk₂ j₂) := by
  rw [Commute, SemiconjBy, cylPgTilZ_def, cylPgTilZ_def, cylPgAncZ_def, cylPgAncZ_def,
    lpPauliZOp_comm]
lemma cylPgTilX_mul_cylPgTilZ_same (k : ℕ) (hk : k < Sx) (j : ℤ) :
    cylPgTilX (Lx := Lx) k hk j * cylPgTilZ k hk j = -(cylPgTilZ k hk j * cylPgTilX k hk j) := by
  let a : CylPgSite Lx Sx := Sum.inr (⟨k, hk⟩, j)
  have hanti : lpPauliXProdOp {a} * lpPauliZProdOp {a} =
      -(lpPauliZProdOp {a} * lpPauliXProdOp {a}) := by
    simpa [neg_one_smul] using lpPauliXProdOp_mul_lpPauliZProdOp_comm {a} {a}
  rw [cylPgTilX_eq_pauliWord, cylPgTilZ_def, cylPgAncZ_def, ← lpPauliZProdOp_singleton, mul_assoc,
    lpPauliZProdOp_comm _ {a}, ← mul_assoc, hanti, neg_mul, mul_assoc]
lemma cylPgTilX_comm_cylPgTilZ_of_ne {k₁ k₂ : ℕ} (hk₁ : k₁ < Sx) (hk₂ : k₂ < Sx)
    {j₁ j₂ : ℤ} (hne : (k₁, j₁) ≠ (k₂, j₂)) :
    Commute (cylPgTilX (Lx := Lx) k₁ hk₁ j₁) (cylPgTilZ k₂ hk₂ j₂) := by
  rw [cylPgTilX_eq_pauliWord, cylPgTilZ_def, cylPgAncZ_def, ← lpPauliZProdOp_singleton]
  conv_rhs => rw [← one_mul (lpPauliZProdOp _), ← lpPauliXProdOp_empty (Λ := CylPgSite Lx Sx)]
  refine lpCommute_pauliWord ?_; rw [Finset.singleton_inter_of_notMem fun h ↦ by
    simp only [Finset.mem_singleton, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact hne (Prod.ext h.1 h.2)]; simp

/-- Every dressed $\tilde Z$ commutes with every Gauss-law generator `cylPartGaussOp`. -/
lemma cylPgTilZ_comm_cylPartGaussOp (k : ℕ) (hk : k < Sx) (j : ℤ)
    (k' : ℕ) (hk1' : 1 ≤ k') (hk2' : k' < Sx) (j' : ℤ) :
    Commute (cylPgTilZ (Lx := Lx) k hk j) (cylPartGaussOp k' hk1' hk2' j') := by
  rw [cylPgTilZ_def, cylPgAncZ_def, cylPartGaussOp_eq_pauliWord, ← lpPauliZProdOp_singleton,
    ← one_mul (lpPauliZProdOp _), ← lpPauliXProdOp_empty (Λ := CylPgSite Lx Sx)]
  exact lpCommute_pauliWord (by simp)

private lemma cylPg_bdy_gauss_inter_card_eq {k t : ℕ} (hk : k < Sx) (ht : t < Lx)
    (k' : ℕ) (hk1' : 1 ≤ k') (hk2' : k' < Sx) (hk' : k' < Lx) (j j' : ℤ)
    (hk_cond : k' = t ↔ (k = k' ∨ k = k' - 1)) :
    (({Sum.inr (⟨k, hk⟩, j)} : Finset (CylPgSite Lx Sx)) ∩
        {Sum.inr (⟨k', hk2'⟩, j'), Sum.inr (⟨k' - 1, by omega⟩, j'),
          Sum.inr (⟨k' - 1, by omega⟩, j' - 1), Sum.inr (⟨k', hk2'⟩, j' - 1)}).card =
      (({Sum.inl ((k' : ZMod Lx), j')} : Finset (CylPgSite Lx Sx)) ∩
        ({((t : ZMod Lx), j), ((t : ZMod Lx), j + 1)} :
          Finset (ZMod Lx × ℤ)).image (Sum.inl : ZMod Lx × ℤ → CylPgSite Lx Sx)).card := by
  have hr : Sum.inl ((k' : ZMod Lx), j') ∈ ({((t : ZMod Lx), j), ((t : ZMod Lx), j + 1)} :
      Finset (ZMod Lx × ℤ)).image (Sum.inl : ZMod Lx × ℤ → CylPgSite Lx Sx) ↔
      k' = t ∧ (j = j' ∨ j = j' - 1) := by
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, Sum.inl.injEq, Prod.mk.injEq, cylPg_zmod_natCast_eq_iff Lx ht hk']; omega
  simp only [card_singleton_inter, cylPg_mem_ancFour_iff hk hk1' hk2' j j', ← hk_cond, hr]

/-- Every repaired dressed $\tilde X$ commutes with every Gauss-law generator `cylPartGaussOp`. -/
lemma cylPgTilX_comm_cylPartGaussOp (hSxLx : Sx < Lx)
    (k : ℕ) (hk : k < Sx) (j : ℤ) (k' : ℕ) (hk1' : 1 ≤ k') (hk2' : k' < Sx) (j' : ℤ) :
    Commute (cylPgTilX (Lx := Lx) k hk j) (cylPartGaussOp k' hk1' hk2' j') := by
  rw [cylPgTilX_eq_pauliWord, cylPartGaussOp_eq_pauliWord]; refine lpCommute_pauliWord ?_
  by_cases h0 : k = 0
  · subst h0; rw [show cylPgTilXPhysZSupport (Lx := Lx) (Sx := Sx) 0 j =
      {(((1 : ℕ) : ZMod Lx), j), (((1 : ℕ) : ZMod Lx), j + 1)} by simp [cylPgTilXPhysZSupport]]
    exact cylPg_bdy_gauss_inter_card_eq hk (by omega) k' hk1' hk2' (by omega) j j' (by omega)
  · by_cases hS : k = Sx - 1
    · subst hS; rw [show cylPgTilXPhysZSupport (Lx := Lx) (Sx := Sx) (Sx - 1) j =
        {(((Sx - 1 : ℕ) : ZMod Lx), j), (((Sx - 1 : ℕ) : ZMod Lx), j + 1)} by
          simp [cylPgTilXPhysZSupport, h0]]
      exact cylPg_bdy_gauss_inter_card_eq hk (by omega) k' hk1' hk2' (by omega) j j' (by omega)
    · rw [show (cylPgTilXPhysZSupport (Lx := Lx) (Sx := Sx) k j).image
          (Sum.inl : ZMod Lx × ℤ → CylPgSite Lx Sx) = cylPgPlaqSupport ((k : ZMod Lx), j) by
        ext s; simp [cylPgTilXPhysZSupport, h0, hS, cylPgPlaqSupport_def, Prod.mk_add_mk]]
      exact cylPg_plaq_gauss_inter_card_eq hSxLx hk1' hk2' j' hk j

end RepairedGaugeInvariantOperators

section ProjectedDefectHamiltoniansAndFlip

variable {Lx Sx : ℕ}

/-- Half-projector commutation helper on bounded linear operators. -/
lemma lpCommute_half_one_add {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {a b : H →L[ℂ] H} (h : Commute a b) :
    Commute ((1 / 2 : ℂ) • (1 + a)) ((1 / 2 : ℂ) • (1 + b)) := by
  rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
  congr 1; simp only [add_mul, mul_add, one_mul, mul_one, h.eq, add_assoc, add_left_comm]
private lemma lpMul_noncommProd_half_one_add {α H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (V : Finset α) (g : α → H →L[ℂ] H) (hsq : ∀ v, g v * g v = 1)
    (hcomm : (↑V : Set α).Pairwise (Function.onFun Commute (fun v ↦ (1 / 2 : ℂ) • (1 + g v))))
    {v : α} (hv : v ∈ V) : g v * V.noncommProd (fun u ↦ (1 / 2 : ℂ) • (1 + g u)) hcomm =
      V.noncommProd (fun u ↦ (1 / 2 : ℂ) • (1 + g u)) hcomm := by
  classical
  have hsplit := (Finset.noncommProd_congr (Finset.insert_erase hv).symm (fun _ _ ↦ rfl)
    hcomm).trans (Finset.noncommProd_insert_of_notMem (V.erase v) v _ _ (Finset.notMem_erase v V))
  rw [hsplit, ← mul_assoc, show g v * ((1 / 2 : ℂ) • (1 + g v)) = (1 / 2 : ℂ) • (1 + g v) by
    rw [mul_smul_comm, mul_add, mul_one, hsq v, add_comm (1 : H →L[ℂ] H)]]

/-- Gauge-sector projector $\widehat P_{G, R} = \prod_{1 \le k < S_x, j \in [-R, R]}
\frac{1 + G_{(k,j)}}{2}$ onto $G_{(k,j)} = +1$ on `cylPgSpace Lx Sx`. -/
noncomputable def projCylPartGauss (R : ℕ) : cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx :=
  ((Finset.Ico 1 Sx).attach ×ˢ lpWindow R).noncommProd
    (fun v ↦ (1 / 2 : ℂ) • (1 + cylPartGaussOp v.1.1 (Finset.mem_Ico.mp v.1.2).1
      (Finset.mem_Ico.mp v.1.2).2 v.2))
    (fun _ _ _ _ _ ↦ lpCommute_half_one_add (cylPartGaussOp_comm _ _ _ _ _ _ _ _))
lemma projCylPartGauss_def (R : ℕ) : projCylPartGauss (Lx := Lx) (Sx := Sx) R =
    ((Finset.Ico 1 Sx).attach ×ˢ lpWindow R).noncommProd
      (fun v ↦ (1 / 2 : ℂ) • (1 + cylPartGaussOp v.1.1 (Finset.mem_Ico.mp v.1.2).1
        (Finset.mem_Ico.mp v.1.2).2 v.2))
      (fun _ _ _ _ _ ↦ lpCommute_half_one_add (cylPartGaussOp_comm _ _ _ _ _ _ _ _)) := by rfl

/-- Projecting onto `projCylPartGauss R` absorbs every in-window generator `cylPartGaussOp`. -/
lemma cylPartGaussOp_mul_projCylPartGauss (R : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < Sx)
    {j : ℤ} (hj : j ∈ lpWindow R) :
    cylPartGaussOp (Lx := Lx) k hk1 hk2 j * projCylPartGauss R = projCylPartGauss R := by
  rw [projCylPartGauss_def]
  exact lpMul_noncommProd_half_one_add ((Finset.Ico 1 Sx).attach ×ˢ lpWindow R)
    (fun v ↦ cylPartGaussOp v.1.1 (Finset.mem_Ico.mp v.1.2).1 (Finset.mem_Ico.mp v.1.2).2 v.2)
    (fun _ ↦ cylPartGaussOp_mul_self _ _ _ _) _
    (v := (⟨k, Finset.mem_Ico.mpr ⟨hk1, hk2⟩⟩, j))
    (Finset.mem_product.mpr ⟨Finset.mem_attach _ _, hj⟩)

/-- Dual four-body plaquette operator $\tilde Z_{(k-1,j-1)} \tilde Z_{(k-1,j)}
\tilde Z_{(k,j-1)} \tilde Z_{(k,j)}$ for $1 \le k < S_x$. -/
noncomputable def cylPgTilZPlaq (k : ℕ) (hk : k < Sx) (j : ℤ) :
    cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx :=
  cylPgTilZ (k - 1) (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk) (j - 1) *
    cylPgTilZ (k - 1) (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk) j *
    cylPgTilZ k hk (j - 1) * cylPgTilZ k hk j
lemma cylPgTilZPlaq_def (k : ℕ) (hk : k < Sx) (j : ℤ) : cylPgTilZPlaq (Lx := Lx) k hk j =
    cylPgTilZ (k - 1) (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk) (j - 1) *
      cylPgTilZ (k - 1) (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk) j *
      cylPgTilZ k hk (j - 1) * cylPgTilZ k hk j := by rfl

/-- Under `projCylPartGauss R`, `cylPgX (k, j)` reduces to the four-body $\tilde Z$ plaquette. -/
lemma cylPgX_mul_projCylPartGauss (R : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < Sx)
    {j : ℤ} (hj : j ∈ lpWindow R) : cylPgX (Lx := Lx) ((k : ZMod Lx), j) * projCylPartGauss R =
      (cylPgTilZ (k - 1) (by omega) (j - 1) * cylPgTilZ (k - 1) (by omega) j *
        cylPgTilZ k hk2 (j - 1) * cylPgTilZ k hk2 j) * projCylPartGauss R := by
  rw [← cylPgTilZPlaq_def]
  have hZ : cylPgTilZPlaq (Lx := Lx) k hk2 j * cylPartGaussOp k hk1 hk2 j =
      cylPgX ((k : ZMod Lx), j) := by
    rw [cylPgTilZPlaq_def, cylPartGaussOp_eq_pauliWord, cylPgX_def, ← lpPauliXProdOp_singleton]
    simp only [cylPgTilZ_def, cylPgAncZ_def]
    have h4 : lpPauliZOp (Sum.inr (⟨k - 1, by omega⟩, j - 1) : CylPgSite Lx Sx) *
        lpPauliZOp (Sum.inr (⟨k - 1, by omega⟩, j)) *
        lpPauliZOp (Sum.inr (⟨k, hk2⟩, j - 1)) * lpPauliZOp (Sum.inr (⟨k, hk2⟩, j)) =
        lpPauliZProdOp {Sum.inr (⟨k, hk2⟩, j), Sum.inr (⟨k - 1, by omega⟩, j),
          Sum.inr (⟨k - 1, by omega⟩, j - 1), Sum.inr (⟨k, hk2⟩, j - 1)} := by
      rw [← lpZProd_four_distinct]; · congr 1; ext s; simp; tauto
      all_goals (intro h; simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h; omega)
    rw [h4, ← mul_assoc _ (lpPauliXProdOp _), lpZProd_mul_lpXProd_of_disjoint (by ext s; simp),
      mul_assoc, lpPauliZProdOp_mul_self, mul_one]
  have hG := congr_arg (cylPgTilZPlaq (Lx := Lx) k hk2 j * ·)
    (cylPartGaussOp_mul_projCylPartGauss R hk1 hk2 hj)
  rwa [← mul_assoc, hZ] at hG

/-- Projected left–right defect cylinder Hamiltonian $H^{\mathcal{D}_R, 0; \mathcal{D}_L, S_x}_c$
on `lpWindow R` (Eq. `eqn:defect_hamiltonian_xm_cyl_gauss_laws_LEFT_RIGHT`, L3944–3946). -/
noncomputable def cylHamDR0DLSx [NeZero Sx] (R : ℕ) (g : ℝ) :
    cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx :=
  (∑ j ∈ lpWindow R, ((g⁻¹ : ℂ) • (cylPgZ (0, j) * cylPgZ (0, j + 1) *
      cylPgTilX 0 (NeZero.pos Sx) j) + (g : ℂ) • cylPgX (0, j))) +
    (∑ k ∈ (Finset.Ico 1 (Sx - 1)).attach, ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • cylPgTilX k.1 (Nat.lt_of_lt_pred (Finset.mem_Ico.mp k.2).2) j +
        (g : ℂ) • cylPgTilZPlaq k.1 (Nat.lt_of_lt_pred (Finset.mem_Ico.mp k.2).2) j)) +
    (∑ j ∈ lpWindow R, ((g⁻¹ : ℂ) • (cylPgTilX (Sx - 1) (Nat.sub_lt (NeZero.pos Sx) one_pos) j *
        cylPgZ ((Sx : ZMod Lx), j + 1) * cylPgZ ((Sx : ZMod Lx), j)) +
      (g : ℂ) • cylPgTilZPlaq (Sx - 1) (Nat.sub_lt (NeZero.pos Sx) one_pos) j)) +
    (∑ k ∈ Finset.Ico Sx Lx, ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • cylPgBarePlaquette ((k : ZMod Lx), j) + (g : ℂ) • cylPgX ((k : ZMod Lx), j)))
lemma cylHamDR0DLSx_def [NeZero Sx] (R : ℕ) (g : ℝ) :
    cylHamDR0DLSx (Lx := Lx) (Sx := Sx) R g =
      (∑ j ∈ lpWindow R, ((g⁻¹ : ℂ) • (cylPgZ (0, j) * cylPgZ (0, j + 1) *
          cylPgTilX 0 (NeZero.pos Sx) j) + (g : ℂ) • cylPgX (0, j))) +
        (∑ k ∈ (Finset.Ico 1 (Sx - 1)).attach, ∑ j ∈ lpWindow R,
          ((g⁻¹ : ℂ) • cylPgTilX k.1 (Nat.lt_of_lt_pred (Finset.mem_Ico.mp k.2).2) j +
            (g : ℂ) • cylPgTilZPlaq k.1 (Nat.lt_of_lt_pred (Finset.mem_Ico.mp k.2).2) j)) +
        (∑ j ∈ lpWindow R, ((g⁻¹ : ℂ) • (cylPgTilX (Sx - 1)
            (Nat.sub_lt (NeZero.pos Sx) one_pos) j * cylPgZ ((Sx : ZMod Lx), j + 1) *
            cylPgZ ((Sx : ZMod Lx), j)) +
          (g : ℂ) • cylPgTilZPlaq (Sx - 1) (Nat.sub_lt (NeZero.pos Sx) one_pos) j)) +
        (∑ k ∈ Finset.Ico Sx Lx, ∑ j ∈ lpWindow R,
          ((g⁻¹ : ℂ) • cylPgBarePlaquette ((k : ZMod Lx), j) +
            (g : ℂ) • cylPgX ((k : ZMod Lx), j))) := by rfl

private lemma cylPgBare_mul_ancX_zero [NeZero Sx] (hSx : 2 ≤ Sx) (hSxLx : Sx < Lx) (j : ℤ) :
    cylPgBarePlaquette (Lx := Lx) (Sx := Sx) (0, j) * cylPgAncX (⟨0, NeZero.pos Sx⟩, j) =
      cylPgZ (0, j) * cylPgZ (0, j + 1) * cylPgTilX 0 (NeZero.pos Sx) j := by
  have h01 : (0 : ZMod Lx) ≠ 1 := fun h ↦ by
    rw [← Nat.cast_zero, ← Nat.cast_one] at h
    have := (cylPg_zmod_natCast_eq_iff Lx (by omega) (by omega)).mp h; omega
  rw [cylPgTilX_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), cylPgBarePlaquette_def,
    cylPgPlaqSupport_def]; simp only [Prod.mk_add_mk, zero_add, add_zero]
  rw [cylPgZ_def, cylPgZ_def, cylPgZ_def, cylPgZ_def, cylPgAncX_def,
    ← mul_assoc (lpPauliZOp _ * lpPauliZOp _), ← lpZProd_two_distinct (by simp),
    mul_assoc (lpPauliZProdOp _), ← lpZProd_two_distinct (by simp), ← mul_assoc,
    lpPauliZProdOp_mul]
  congr 2; ext s; rcases s with ⟨x, y⟩ | a
  · by_cases hx0 : x = 0 <;> by_cases hx1 : x = 1 <;>
      simp [Finset.mem_symmDiff, hx0, hx1, h01, h01.symm]
  · simp [Finset.mem_symmDiff]
private lemma cylPgBare_mul_ancX_right [NeZero Sx] (hSx : 2 ≤ Sx) (hSxLx : Sx < Lx) (j : ℤ) :
    cylPgBarePlaquette (Lx := Lx) (Sx := Sx) (((Sx - 1 : ℕ) : ZMod Lx), j) *
        cylPgAncX (⟨Sx - 1, Nat.sub_lt (NeZero.pos Sx) one_pos⟩, j) =
      cylPgTilX (Sx - 1) (Nat.sub_lt (NeZero.pos Sx) one_pos) j *
        cylPgZ ((Sx : ZMod Lx), j + 1) * cylPgZ ((Sx : ZMod Lx), j) := by
  have hne : ((Sx - 1 : ℕ) : ZMod Lx) ≠ (Sx : ZMod Lx) := fun h ↦ by
    have := (cylPg_zmod_natCast_eq_iff Lx (by omega) hSxLx).mp h; omega
  have hadd : ((Sx - 1 : ℕ) : ZMod Lx) + 1 = (Sx : ZMod Lx) := by
    rw [show ((Sx - 1 : ℕ) : ZMod Lx) + 1 = ((Sx - 1 + 1 : ℕ) : ZMod Lx) by push_cast; ring,
      Nat.sub_add_cancel (by omega)]
  rw [cylPgBarePlaquette_def, cylPgAncX_def, ← lpPauliXProdOp_singleton,
    lpZProd_mul_lpXProd_of_disjoint (by ext s; simp [cylPgPlaqSupport_def]),
    cylPgTilX_eq_pauliWord, cylPgZ_def, cylPgZ_def, ← lpPauliZProdOp_singleton,
    ← lpPauliZProdOp_singleton, mul_assoc, mul_assoc (lpPauliXProdOp _), lpPauliZProdOp_mul,
    lpPauliZProdOp_mul, cylPgTilXPhysZSupport, ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.image_insert, Finset.image_singleton]
  congr 2; ext s; rcases s with ⟨x, y⟩ | a
  · by_cases hx0 : x = ((Sx - 1 : ℕ) : ZMod Lx) <;> by_cases hx1 : x = (Sx : ZMod Lx) <;>
      simp [cylPgPlaqSupport_def, Prod.mk_add_mk, hadd, Finset.mem_symmDiff, hx0, hx1, hne,
        hne.symm]; omega
  · simp [cylPgPlaqSupport_def, Finset.mem_symmDiff]
private lemma sum_fin_split_boundary {M : Type*} [AddCommMonoid M] (hSx : 2 ≤ Sx)
    (f : Fin Sx → M) :
    ∑ k : Fin Sx, f k = f ⟨0, by omega⟩ + (∑ k ∈ (Finset.Ico 1 (Sx - 1)).attach,
      f ⟨k.1, Nat.lt_of_lt_pred (Finset.mem_Ico.mp k.2).2⟩) + f ⟨Sx - 1, by omega⟩ := by
  rw [show (Finset.univ : Finset (Fin Sx)) = insert ⟨0, by omega⟩ (insert ⟨Sx - 1, by omega⟩
        ((Finset.Ico 1 (Sx - 1)).attach.image fun k ↦
          ⟨k.1, Nat.lt_of_lt_pred (Finset.mem_Ico.mp k.2).2⟩)) by
      ext ⟨k, hk⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image,
        Finset.mem_attach, true_and, Fin.mk.injEq, Finset.mem_Ico, Subtype.exists, true_iff]
      rcases eq_or_ne k 0 with rfl | h0; · exact Or.inl rfl
      · rcases eq_or_ne k (Sx - 1) with rfl | hS; · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨k, ⟨by omega, by omega⟩, rfl⟩),
    Finset.sum_insert (by simp [Fin.ext_iff]; omega), Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_image (fun a _ b _ h ↦ Subtype.ext (Fin.mk.inj h))]; abel

/-- Gauge-projection identity for the partially gauged infinite cylinder Hamiltonian
(Eq. `eqn:defect_hamiltonian_xm_cyl_gauss_laws_LEFT_RIGHT`, L3944–3946). -/
theorem cylPartGaugedHam_mul_projCylPartGauss [NeZero Sx] (hSx : 2 ≤ Sx) (hSxLx : Sx < Lx)
    (R : ℕ) (g : ℝ) : cylPartGaugedHam (Lx := Lx) (Sx := Sx) R g * projCylPartGauss R =
      cylHamDR0DLSx R g * projCylPartGauss R := by
  rw [cylPartGaugedHam_def, cylHamDR0DLSx_def, sum_fin_split_boundary hSx]; simp only [add_mul,
    Finset.sum_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) rfl
  · exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [smul_mul_assoc, Nat.cast_zero, cylPgBare_mul_ancX_zero hSx hSxLx]
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hk := Finset.mem_Ico.mp k.2; simp only [smul_mul_assoc]
    rw [cylPgTilX_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      cylPgTilZPlaq_def, cylPgX_mul_projCylPartGauss R hk.1 (by omega) hj]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_; simp only [smul_mul_assoc]
    rw [cylPgBare_mul_ancX_right hSx hSxLx, cylPgTilZPlaq_def,
      cylPgX_mul_projCylPartGauss R (by omega) (Nat.sub_lt (NeZero.pos Sx) one_pos) hj]

/-- Defect-flip unitary $\mathcal{U}^{L \to R}_{\mathrm{flip}}$ on `lpWindow N` mapping the
left-pointing $\mathcal{D}_L$ defect at $S_x$ to a right-pointing $\mathcal{D}_R$ defect at
$S_x - \frac{1}{2}$ (Eq. `eqn:flipping_DL_to_DR`, L3961). -/
noncomputable def cylPgUFlipLR [NeZero Sx] (N : ℕ) :
    unitary (cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx) :=
  lpCzProd (lpShiftCzEdges N (fun j ↦ Sum.inr (⟨Sx - 1, Nat.sub_lt (NeZero.pos Sx) one_pos⟩, j))
    (fun j ↦ Sum.inl ((Sx : ZMod Lx), j)))
lemma cylPgUFlipLR_def [NeZero Sx] (N : ℕ) : cylPgUFlipLR (Lx := Lx) (Sx := Sx) N = lpCzProd
    (lpShiftCzEdges N (fun j ↦ Sum.inr (⟨Sx - 1, Nat.sub_lt (NeZero.pos Sx) one_pos⟩, j))
      (fun j ↦ Sum.inl ((Sx : ZMod Lx), j))) := by rfl

/-- Flipped right-pointing defect Hamiltonian $H^{\mathcal{D}_R, 0; \mathcal{D}_R, S_x - 1/2}_c$
on `lpWindow R` (Eq. `eqn:defect_hamiltonian_xm_cyl_gauss_laws_RIGHT`, L3968–3970). -/
noncomputable def cylHamDR0DRSxHalf [NeZero Sx] (R : ℕ) (g : ℝ) :
    cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx :=
  (∑ j ∈ lpWindow R, ((g⁻¹ : ℂ) • (cylPgZ (0, j) * cylPgZ (0, j + 1) *
      cylPgTilX 0 (NeZero.pos Sx) j) + (g : ℂ) • cylPgX (0, j))) +
    (∑ k ∈ (Finset.Ico 1 Sx).attach, ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • cylPgTilX k.1 (Finset.mem_Ico.mp k.2).2 j +
        (g : ℂ) • cylPgTilZPlaq k.1 (Finset.mem_Ico.mp k.2).2 j)) +
    (∑ j ∈ lpWindow R, ((g⁻¹ : ℂ) • cylPgBarePlaquette ((Sx : ZMod Lx), j) +
      (g : ℂ) • (cylPgTilZ (Sx - 1) (Nat.sub_lt (NeZero.pos Sx) one_pos) j *
        cylPgTilZ (Sx - 1) (Nat.sub_lt (NeZero.pos Sx) one_pos) (j - 1) *
        cylPgX ((Sx : ZMod Lx), j)))) +
    (∑ k ∈ Finset.Ico (Sx + 1) Lx, ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • cylPgBarePlaquette ((k : ZMod Lx), j) + (g : ℂ) • cylPgX ((k : ZMod Lx), j)))
lemma cylHamDR0DRSxHalf_def [NeZero Sx] (R : ℕ) (g : ℝ) :
    cylHamDR0DRSxHalf (Lx := Lx) (Sx := Sx) R g =
      (∑ j ∈ lpWindow R, ((g⁻¹ : ℂ) • (cylPgZ (0, j) * cylPgZ (0, j + 1) *
          cylPgTilX 0 (NeZero.pos Sx) j) + (g : ℂ) • cylPgX (0, j))) +
        (∑ k ∈ (Finset.Ico 1 Sx).attach, ∑ j ∈ lpWindow R,
          ((g⁻¹ : ℂ) • cylPgTilX k.1 (Finset.mem_Ico.mp k.2).2 j +
            (g : ℂ) • cylPgTilZPlaq k.1 (Finset.mem_Ico.mp k.2).2 j)) +
        (∑ j ∈ lpWindow R, ((g⁻¹ : ℂ) • cylPgBarePlaquette ((Sx : ZMod Lx), j) +
          (g : ℂ) • (cylPgTilZ (Sx - 1) (Nat.sub_lt (NeZero.pos Sx) one_pos) j *
            cylPgTilZ (Sx - 1) (Nat.sub_lt (NeZero.pos Sx) one_pos) (j - 1) *
            cylPgX ((Sx : ZMod Lx), j)))) +
        (∑ k ∈ Finset.Ico (Sx + 1) Lx, ∑ j ∈ lpWindow R,
          ((g⁻¹ : ℂ) • cylPgBarePlaquette ((k : ZMod Lx), j) +
            (g : ℂ) • cylPgX ((k : ZMod Lx), j))) := by rfl

private lemma conj_uFlipLR_word_disjoint [NeZero Sx] (N : ℕ) {sx sz : Finset (CylPgSite Lx Sx)}
    (hf : ∀ q ∈ sx, ∀ a, q ≠ Sum.inr (⟨Sx - 1, Nat.sub_lt (NeZero.pos Sx) one_pos⟩, a))
    (hg : ∀ q ∈ sx, ∀ a, q ≠ Sum.inl ((Sx : ZMod Lx), a)) :
    Unitary.conjStarAlgAut ℂ (cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx)
      (cylPgUFlipLR N) (lpPauliXProdOp sx * lpPauliZProdOp sz) =
      lpPauliXProdOp sx * lpPauliZProdOp sz := by
  rw [cylPgUFlipLR_def]; exact conjStarAlgAut_lpShiftCz_disjoint _ _ (fun _ _ ↦ by simp) hf hg
private lemma conj_uFlipLR_zProd [NeZero Sx] (N : ℕ) (sz : Finset (CylPgSite Lx Sx)) :
    Unitary.conjStarAlgAut ℂ (cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx)
      (cylPgUFlipLR N) (lpPauliZProdOp sz) = lpPauliZProdOp sz := by
  rw [← one_mul (lpPauliZProdOp sz), ← lpPauliXProdOp_empty (Λ := CylPgSite Lx Sx)]
  exact conj_uFlipLR_word_disjoint N (by simp) (by simp)

/-- The flip unitary `cylPgUFlipLR N` commutes with the Gauss projector `projCylPartGauss R`. -/
theorem cylPgUFlipLR_comm_projCylPartGauss [NeZero Sx] (hSxLx : Sx < Lx) (N R : ℕ) :
    Commute (cylPgUFlipLR (Lx := Lx) (Sx := Sx) N : cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx)
      (projCylPartGauss R) := by
  rw [projCylPartGauss_def]; refine Finset.noncommProd_commute _ _ _ _ fun v _ ↦
    ((Commute.one_right _).add_right ?_).smul_right _
  have hv := Finset.mem_Ico.mp v.1.2
  have hconj : Unitary.conjStarAlgAut ℂ (cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx)
      (cylPgUFlipLR N) (cylPartGaussOp v.1.1 hv.1 hv.2 v.2) =
      cylPartGaussOp v.1.1 hv.1 hv.2 v.2 := by
    rw [cylPartGaussOp_eq_pauliWord]
    refine conj_uFlipLR_word_disjoint N (by simp) fun q hq a h ↦ ?_
    rw [Finset.mem_singleton] at hq; subst hq
    have := (cylPg_zmod_natCast_eq_iff Lx (by omega) hSxLx).mp (Prod.mk.inj (Sum.inl.inj h)).1
    omega
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] at hconj
  have hm := congr_arg (· * (cylPgUFlipLR (Lx := Lx) (Sx := Sx) N :
    cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx)) hconj
  rwa [mul_assoc, ← Submonoid.coe_mul, Unitary.star_mul_self, OneMemClass.coe_one, mul_one] at hm

private lemma conj_uFlipLR_right_bdy [NeZero Sx] (hSx : 2 ≤ Sx) (hSxLx : Sx < Lx)
    {N : ℕ} {j : ℤ} (hjW : j ∈ lpWindow N) :
    Unitary.conjStarAlgAut ℂ (cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx) (cylPgUFlipLR N)
      (cylPgTilX (Sx - 1) (Nat.sub_lt (NeZero.pos Sx) one_pos) j *
        cylPgZ ((Sx : ZMod Lx), j + 1) * cylPgZ ((Sx : ZMod Lx), j)) =
      cylPgTilX (Sx - 1) (Nat.sub_lt (NeZero.pos Sx) one_pos) j := by
  let f : ℤ → CylPgSite Lx Sx :=
    fun y ↦ Sum.inr (⟨Sx - 1, Nat.sub_lt (NeZero.pos Sx) one_pos⟩, y)
  let gcol : ℤ → CylPgSite Lx Sx := fun y ↦ Sum.inl ((Sx : ZMod Lx), y)
  have hne : ((Sx - 1 : ℕ) : ZMod Lx) ≠ (Sx : ZMod Lx) := fun h ↦ by
    have := (cylPg_zmod_natCast_eq_iff Lx (by omega) hSxLx).mp h; omega
  rw [cylPgTilX_eq_pauliWord, cylPgZ_def, cylPgZ_def, ← lpPauliZProdOp_singleton,
    ← lpPauliZProdOp_singleton, mul_assoc, mul_assoc (lpPauliXProdOp _), lpPauliZProdOp_mul,
    lpPauliZProdOp_mul, ← insert_empty_eq (f j), cylPgUFlipLR_def]
  change Unitary.conjStarAlgAut ℂ _ (lpCzProd (lpShiftCzEdges N f gcol)) _ = _
  rw [conjStarAlgAut_lpShiftCz_left f gcol (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2)
    (fun _ _ ↦ by simp [f, gcol]) hjW (by simp) (by simp), insert_empty_eq]
  congr 2; ext s; rcases s with ⟨x, y⟩ | a
  · by_cases hx0 : x = ((Sx - 1 : ℕ) : ZMod Lx) <;> by_cases hx1 : x = (Sx : ZMod Lx) <;>
      simp [gcol, cylPgTilXPhysZSupport, show Sx - 1 ≠ 0 by omega, Finset.mem_symmDiff,
        hx0, hx1, hne, hne.symm]; omega
  · simp [gcol, cylPgTilXPhysZSupport, show Sx - 1 ≠ 0 by omega, Finset.mem_symmDiff]
private lemma conj_uFlipLR_x_Sx [NeZero Sx] {N : ℕ} {j : ℤ}
    (hjW : j ∈ lpWindow N) (hjmW : j - 1 ∈ lpWindow N) :
    Unitary.conjStarAlgAut ℂ (cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx) (cylPgUFlipLR N)
      (cylPgX ((Sx : ZMod Lx), j)) = cylPgTilZ (Sx - 1) (Nat.sub_lt (NeZero.pos Sx) one_pos) j *
        cylPgTilZ (Sx - 1) (Nat.sub_lt (NeZero.pos Sx) one_pos) (j - 1) *
        cylPgX ((Sx : ZMod Lx), j) := by
  let f : ℤ → CylPgSite Lx Sx :=
    fun y ↦ Sum.inr (⟨Sx - 1, Nat.sub_lt (NeZero.pos Sx) one_pos⟩, y)
  let gcol : ℤ → CylPgSite Lx Sx := fun y ↦ Sum.inl ((Sx : ZMod Lx), y)
  rw [cylPgX_def, ← lpPauliXProdOp_singleton, ← mul_one (lpPauliXProdOp {gcol j}),
    ← lpPauliZProdOp_empty (Λ := CylPgSite Lx Sx), ← insert_empty_eq (gcol j), cylPgUFlipLR_def]
  change Unitary.conjStarAlgAut ℂ _ (lpCzProd (lpShiftCzEdges N f gcol)) _ = _
  rw [conjStarAlgAut_lpShiftCz_right f gcol (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2)
    (fun _ _ ↦ by simp [f, gcol]) hjW hjmW (by simp) (by simp), insert_empty_eq,
    show symmDiff (∅ : Finset (CylPgSite Lx Sx)) {f j, f (j - 1)} = {f j, f (j - 1)} by
      rw [← Finset.bot_eq_empty, bot_symmDiff],
    cylPgTilZ_def, cylPgTilZ_def, cylPgAncZ_def, cylPgAncZ_def, lpPauliZProdOp_empty, mul_one,
    ← lpZProd_two_distinct (fun h ↦ by simp at h; omega),
    lpZProd_mul_lpXProd_of_disjoint (by ext s; simp [gcol])]
private lemma sum_Ico_attach_split {M : Type*} [AddCommMonoid M] {Sx : ℕ} (hSx : 2 ≤ Sx)
    (F : (k : ℕ) → k < Sx → M) :
    (∑ k ∈ (Finset.Ico 1 Sx).attach, F k.1 (Finset.mem_Ico.mp k.2).2) =
      (∑ k ∈ (Finset.Ico 1 (Sx - 1)).attach,
        F k.1 (Nat.lt_of_lt_pred (Finset.mem_Ico.mp k.2).2)) + F (Sx - 1) (by omega) := by
  classical
  let G : ℕ → M := fun k ↦ if hk : k < Sx then F k hk else 0
  have ha (n : ℕ) (hn : n ≤ Sx) : (∑ k ∈ (Finset.Ico 1 n).attach,
      F k.1 (lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 hn)) = ∑ k ∈ Finset.Ico 1 n, G k := by
    rw [← Finset.sum_attach (Finset.Ico 1 n) G]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [G, lt_of_lt_of_le (Finset.mem_Ico.mp k.2).2 hn]
  rw [ha Sx le_rfl, ha (Sx - 1) (Nat.sub_le Sx 1),
    show Finset.Ico 1 Sx = insert (Sx - 1) (Finset.Ico 1 (Sx - 1)) by ext k; simp; omega,
    Finset.sum_insert (by simp), add_comm]
  simp [G, show Sx - 1 < Sx by omega]

/-- Conjugating $H^{\mathcal{D}_R, 0; \mathcal{D}_L, S_x}_c$ by `cylPgUFlipLR N` flips
$\mathcal{D}_L \to \mathcal{D}_R$, yielding $H^{\mathcal{D}_R, 0; \mathcal{D}_R, S_x - 1/2}_c$
(Eqs. `eqn:flipping_DL_to_DR` and `eqn:defect_hamiltonian_xm_cyl_gauss_laws_RIGHT`, L3961–3971).
-/
theorem conjStarAlgAut_cylPgUFlipLR_cylHamDR0DLSx [NeZero Sx] (hSx : 2 ≤ Sx) (hSxLx : Sx < Lx)
    {N R : ℕ} (hRN : R + 1 ≤ N) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx)
      (cylPgUFlipLR N) (cylHamDR0DLSx R g) = cylHamDR0DRSxHalf R g := by
  let U := Unitary.conjStarAlgAut ℂ (cylPgSpace Lx Sx →L[ℂ] cylPgSpace Lx Sx) (cylPgUFlipLR N)
  have hX_disj {k : ℕ} (hk : k < Lx) (hneq : k ≠ Sx) (j : ℤ) :
      U (cylPgX ((k : ZMod Lx), j)) = cylPgX ((k : ZMod Lx), j) := by
    rw [cylPgX_def, ← lpPauliXProdOp_singleton, ← mul_one (lpPauliXProdOp _),
      ← lpPauliZProdOp_empty (Λ := CylPgSite Lx Sx)]
    exact (conj_uFlipLR_word_disjoint N (sz := ∅) (by simp) fun q hq a h ↦ by
      rw [Finset.mem_singleton] at hq; subst hq
      exact hneq ((cylPg_zmod_natCast_eq_iff Lx hk hSxLx).mp
        (Prod.mk.inj (Sum.inl.inj h)).1)).trans (by simp)
  have htilX_disj {k : ℕ} (hk : k < Sx - 1) (j : ℤ) :
      U (cylPgTilX k (by omega) j) = cylPgTilX k (by omega) j := by
    rw [cylPgTilX_eq_pauliWord]; exact conj_uFlipLR_word_disjoint N (fun q hq _ h ↦ by
      rw [Finset.mem_singleton] at hq; subst hq
      simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h; omega) (by simp)
  have htilZPlaq (k : ℕ) (hk : k < Sx) (j : ℤ) :
      U (cylPgTilZPlaq k hk j) = cylPgTilZPlaq k hk j := by
    have hZ (m : ℕ) (hm : m < Sx) (y : ℤ) : U (cylPgTilZ m hm y) = cylPgTilZ m hm y := by
      rw [cylPgTilZ_def, cylPgAncZ_def, ← lpPauliZProdOp_singleton]; exact conj_uFlipLR_zProd N _
    rw [cylPgTilZPlaq_def, map_mul, map_mul, map_mul, hZ, hZ, hZ, hZ]
  rw [cylHamDR0DLSx_def, cylHamDR0DRSxHalf_def]; change U _ = _
  rw [map_add, map_add, map_add, add_assoc (U _), add_assoc ((∑ j ∈ lpWindow R, _) + _)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_add, map_smul, map_smul, map_mul, map_mul, cylPgZ_def, cylPgZ_def,
        ← lpPauliZProdOp_singleton, ← lpPauliZProdOp_singleton, conj_uFlipLR_zProd,
        conj_uFlipLR_zProd, htilX_disj (by omega), ← Nat.cast_zero, hX_disj (by omega) (by omega)]
  · rw [sum_Ico_attach_split hSx (fun k hk ↦ ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • cylPgTilX k hk j + (g : ℂ) • cylPgTilZPlaq k hk j)), map_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        have hk := Finset.mem_Ico.mp k.2
        simp only [map_add, map_smul, htilX_disj hk.2, htilZPlaq]) ?_
    rw [map_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [mem_lpWindow] at hj; rw [map_add, map_smul, map_smul,
        conj_uFlipLR_right_bdy hSx hSxLx (N := N) (j := j) (mem_lpWindow.mpr ⟨by omega, by omega⟩),
        htilZPlaq]
  · rw [show Finset.Ico Sx Lx = insert Sx (Finset.Ico (Sx + 1) Lx) by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), map_add, map_sum, map_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ by
      rw [mem_lpWindow] at hj; rw [map_add, map_smul, map_smul, cylPgBarePlaquette_def,
        conj_uFlipLR_zProd, conj_uFlipLR_x_Sx (mem_lpWindow.mpr ⟨by omega, by omega⟩)
          (mem_lpWindow.mpr ⟨by omega, by omega⟩)])
      (Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_add, map_smul, map_smul, cylPgBarePlaquette_def, conj_uFlipLR_zProd,
            hX_disj hk.2 (by omega)])

end ProjectedDefectHamiltoniansAndFlip

end Papers.arxiv_2512_21436
