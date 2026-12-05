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
public import Papers.arxiv_2512_21436.Defs
public import Papers.arxiv_2512_21436.LpCliffordCalculus

/-!
# Infinite Cylinder Duality Circuit, Stabilization, and Bond-Algebraic Automorphism

Formalization of the infinite-cylinder duality circuit of `arXiv:2512.21436v1` (L1331–1604,
L2075–2162, L3129–3156) on `lpQubitSpace`: `CylSite`, `cylUStartPrime`, `cylUFlip`, `cylUStart`,
repaired column sweep `cylUMove`, closing gates `cylUZeroBarZero`, `cylULxMinusOneZero`,
`cylUFinish`, full unitary `cylU`, finite-window stabilization across all intermediate stages,
the bond-algebraic automorphism `Phi_XM`, and `cylLocalHam` duality.
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

private lemma lpConj_mul {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (u v : unitary A) (x : A) : Unitary.conjStarAlgAut ℂ A (u * v) x =
      Unitary.conjStarAlgAut ℂ A u (Unitary.conjStarAlgAut ℂ A v x) := by rw [map_mul]; rfl
private lemma lpConj_star {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (u : unitary A) (x : A) :
    Unitary.conjStarAlgAut ℂ A (star u) (Unitary.conjStarAlgAut ℂ A u x) = x := by
  rw [← lpConj_mul, Unitary.star_mul_self, map_one]; rfl
private lemma lpEmpty_symmDiff {α : Type*} [DecidableEq α] (s : Finset α) :
    symmDiff ∅ s = s := by rw [← Finset.bot_eq_empty, bot_symmDiff]

section CylinderCarriersAndUnitaries

/-- Infinite-cylinder sites: physical `(ZMod Lx × ℤ)` and boundary ancilla `ℤ` at `x = 0̄`. -/
abbrev CylSite (Lx : ℕ) := (ZMod Lx × ℤ) ⊕ ℤ
/-- Infinite-cylinder Hilbert space `lpQubitSpace (CylSite Lx)`. -/
noncomputable abbrev cylSpace (Lx : ℕ) := lpQubitSpace (CylSite Lx)
variable {Lx : ℕ}
/-- Physical single-site Pauli-$X$ on `cylSpace Lx`. -/
noncomputable def cylX (q : ZMod Lx × ℤ) : cylSpace Lx →L[ℂ] cylSpace Lx := lpPauliXOp (Sum.inl q)
/-- Physical single-site Pauli-$Z$ on `cylSpace Lx`. -/
noncomputable def cylZ (q : ZMod Lx × ℤ) : cylSpace Lx →L[ℂ] cylSpace Lx := lpPauliZOp (Sum.inl q)
/-- Boundary ancilla Pauli-$X$ at $(0\text{-bar}, j)$ on `cylSpace Lx`. -/
noncomputable def cylAncX (j : ℤ) : cylSpace Lx →L[ℂ] cylSpace Lx := lpPauliXOp (Sum.inr j)
/-- Boundary ancilla Pauli-$Z$ at $(0\text{-bar}, j)$ on `cylSpace Lx`. -/
noncomputable def cylAncZ (j : ℤ) : cylSpace Lx →L[ℂ] cylSpace Lx := lpPauliZOp (Sum.inr j)
lemma cylX_def (q : ZMod Lx × ℤ) : cylX q = lpPauliXOp (Sum.inl q) := by rfl
lemma cylZ_def (q : ZMod Lx × ℤ) : cylZ q = lpPauliZOp (Sum.inl q) := by rfl
lemma cylAncX_def (j : ℤ) : cylAncX (Lx := Lx) j = lpPauliXOp (Sum.inr j) := by rfl
lemma cylAncZ_def (j : ℤ) : cylAncZ (Lx := Lx) j = lpPauliZOp (Sum.inr j) := by rfl

/-- Four physical corners of plaquette `q` on the infinite cylinder. -/
def cylPlaqSupport (q : ZMod Lx × ℤ) : Finset (CylSite Lx) :=
  {Sum.inl q, Sum.inl (q + (1, 0)), Sum.inl (q + (0, 1)), Sum.inl (q + (1, 1))}
/-- Bare four-body plaquette $B_q$ on `cylSpace Lx`. -/
noncomputable def cylBarePlaquette (q : ZMod Lx × ℤ) : cylSpace Lx →L[ℂ] cylSpace Lx :=
  lpPauliZProdOp (cylPlaqSupport q)
lemma cylBarePlaquette_def (q : ZMod Lx × ℤ) :
    cylBarePlaquette q = lpPauliZProdOp (cylPlaqSupport q) := by rfl
/-- Pauli-$Z$ support of the minimally gauged plaquette $\tilde B_q$ on `cylSpace Lx`. -/
def cylExtPlaqSupport (q : ZMod Lx × ℤ) : Finset (CylSite Lx) :=
  if q.1 = 0 then insert (Sum.inr q.2) (cylPlaqSupport q) else cylPlaqSupport q
/-- Minimally gauged plaquette $\tilde B_q$ on `cylSpace Lx` (coupled to `cylAncZ` at `q.1 = 0`).
-/
noncomputable def cylExtPlaquette (q : ZMod Lx × ℤ) : cylSpace Lx →L[ℂ] cylSpace Lx :=
  if q.1 = 0 then cylBarePlaquette q * cylAncZ q.2 else cylBarePlaquette q
lemma cylExtPlaquette_def (q : ZMod Lx × ℤ) : cylExtPlaquette q =
    if q.1 = 0 then cylBarePlaquette q * cylAncZ q.2 else cylBarePlaquette q := by rfl
lemma cylExtPlaquette_eq_lpPauliZProdOp (q : ZMod Lx × ℤ) :
    cylExtPlaquette q = lpPauliZProdOp (cylExtPlaqSupport q) := by
  rw [cylExtPlaquette_def, cylExtPlaqSupport]; split_ifs with hq
  · have hn : (Sum.inr q.2 : CylSite Lx) ∉ cylPlaqSupport q := by simp [cylPlaqSupport]
    rw [cylBarePlaquette_def, cylAncZ_def, ← lpPauliZProdOp_singleton, lpPauliZProdOp_mul]
    congr 1; ext s; by_cases hs : s = Sum.inr q.2 <;> simp [Finset.mem_symmDiff, hs, hn]
  · exact cylBarePlaquette_def q

/-- Controlled-$Z$ edge set for `cylUFlip` connecting ancilla `(0̄, j)` to column `0`. -/
def cylUFlipEdges (N : ℕ) : Finset (CylSite Lx × CylSite Lx) :=
  lpShiftCzEdges N Sum.inr (fun j ↦ Sum.inl (0, j))
/-- Controlled-$Z$ edge set for `cylUStart` connecting ancilla `(0̄, j)` to column `1`. -/
def cylUStartEdges (N : ℕ) : Finset (CylSite Lx × CylSite Lx) :=
  lpShiftCzEdges N Sum.inr (fun j ↦ Sum.inl (1, j))
/-- Controlled-$Z$ edge set for `cylUStartPrime` connecting ancilla `(0̄, j)` to columns `0, 1`. -/
def cylUStartPrimeEdges (N : ℕ) : Finset (CylSite Lx × CylSite Lx) :=
  cylUFlipEdges N ∪ cylUStartEdges N
/-- Unflipped start unitary $\mathcal{U}'_s$ (Eq. (S2) / L1533) on `lpWindow N`. -/
noncomputable def cylUStartPrime (N : ℕ) : unitary (cylSpace Lx →L[ℂ] cylSpace Lx) :=
  lpCzProd (cylUStartPrimeEdges N) * lpHadamardProd ((lpWindow N).image Sum.inr)
/-- Defect-flip unitary $\mathcal{U}_{\mathrm{flip}}$ (Eq. (L1554)) on `lpWindow N`. -/
noncomputable def cylUFlip (N : ℕ) : unitary (cylSpace Lx →L[ℂ] cylSpace Lx) :=
  lpCzProd (cylUFlipEdges N)
/-- Flipped start unitary $\mathcal{U}_s := \mathcal{U}_{\mathrm{flip}} \mathcal{U}'_s$ (L1561).
-/
noncomputable def cylUStart (N : ℕ) : unitary (cylSpace Lx →L[ℂ] cylSpace Lx) :=
  cylUFlip N * cylUStartPrime N

lemma cylUStart_eq (h01 : (0 : ZMod Lx) ≠ 1) (N : ℕ) :
    (cylUStart N : unitary (cylSpace Lx →L[ℂ] cylSpace Lx)) =
      lpCzHadamard N Sum.inr (fun j ↦ Sum.inl (1, j)) := by
  have hdisj : Disjoint (cylUFlipEdges (Lx := Lx) N) (cylUStartEdges (Lx := Lx) N) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases mem_lpShiftCzEdges.mp h1 with ⟨j, _, rfl | rfl⟩ <;>
      rcases mem_lpShiftCzEdges.mp h2 with ⟨k, _, h2 | h2⟩ <;>
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h2 <;> exact h01 h2.2.1
  have hsym : symmDiff (cylUFlipEdges (Lx := Lx) N) (cylUFlipEdges N ∪ cylUStartEdges N) =
      cylUStartEdges N := by
    ext e; by_cases h1 : e ∈ cylUFlipEdges (Lx := Lx) N <;>
      by_cases h2 : e ∈ cylUStartEdges (Lx := Lx) N
    · exact absurd h2 (Finset.disjoint_left.mp hdisj h1)
    all_goals simp [Finset.mem_symmDiff, h1, h2]
  rw [cylUStart, cylUFlip, cylUStartPrime, ← mul_assoc, lpCzProd_mul_lpCzProd,
    cylUStartPrimeEdges, hsym, cylUStartEdges, lpCzHadamard_def]

lemma cylUStartPrime_eq_flip_mul_start (N : ℕ) :
    (cylUStartPrime N : unitary (cylSpace Lx →L[ℂ] cylSpace Lx)) = cylUFlip N * cylUStart N := by
  rw [cylUStart, ← mul_assoc, cylUFlip, lpCzProd_mul_lpCzProd, symmDiff_self,
    Finset.bot_eq_empty, lpCzProd_empty, one_mul]

lemma cylUFlip_eq_prod (N : ℕ) : (cylUFlip N : unitary (cylSpace Lx →L[ℂ] cylSpace Lx)) =
    (lpWindow N).noncommProd (fun j ↦ lpCzUnitary (Sum.inr j) (Sum.inl ((0 : ZMod Lx), j + 1)) *
      lpCzUnitary (Sum.inr j) (Sum.inl ((0 : ZMod Lx), j)))
      (fun _ _ _ _ _ ↦ (lpCzUnitary_mul_comm _ _ _ _).mul_left (lpCzUnitary_mul_comm _ _ _ _)
        |>.mul_right ((lpCzUnitary_mul_comm _ _ _ _).mul_left (lpCzUnitary_mul_comm _ _ _ _))) := by
  rw [cylUFlip, cylUFlipEdges, lpShiftCzEdges_def]
  exact lpCzProd_shiftEdges (lpWindow N) Sum.inr _ Sum.inr_injective
    (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2)

/-- Repaired column-movement unitary $\mathcal{U}_{k-1, k}$ (`cylUMove N k`, L1568/L1581). -/
noncomputable def cylUMove (N : ℕ) (k : ZMod Lx) : unitary (cylSpace Lx →L[ℂ] cylSpace Lx) :=
  lpShiftMove N (fun j ↦ Sum.inl (k, j)) (fun j ↦ Sum.inl (k + 1, j))

lemma cylUMove_eq_prod (N : ℕ) (k : ZMod Lx) : cylUMove N k =
    ((lpWindow N).noncommProd (fun j ↦ lpCzUnitary (Sum.inl (k, j)) (Sum.inl (k + 1, j + 1)) *
      lpCzUnitary (Sum.inl (k, j)) (Sum.inl (k + 1, j)))
      (fun _ _ _ _ _ ↦ (lpCzUnitary_mul_comm _ _ _ _).mul_left (lpCzUnitary_mul_comm _ _ _ _)
        |>.mul_right ((lpCzUnitary_mul_comm _ _ _ _).mul_left (lpCzUnitary_mul_comm _ _ _ _)))) *
    ((lpWindow N).noncommProd (fun j ↦ lpHadamardUnitary (Sum.inl (k, j)))
      (fun _ _ _ _ _ ↦ lpHadamardUnitary_mul_comm _ _)) *
    lpCxStaircase (-(N : ℤ) + 1) (N : ℤ) (fun j ↦ Sum.inl (k, j)) := by
  have hinj (c : ZMod Lx) : Function.Injective (fun j ↦ (Sum.inl (c, j) : CylSite Lx)) :=
    fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
  rw [cylUMove, lpShiftMove_def, lpShiftCzEdges_def,
    lpCzProd_shiftEdges _ _ _ (hinj k) (hinj (k + 1)), lpHadamardProd_image _ _ (hinj k)]

/-- Prefix sweep $\mathcal{U}_{m-1, m} \cdots \mathcal{U}_{\bar 0, 1}$ of bulk movement. -/
noncomputable def cylUBulkPrefix (N : ℕ) (m : ℕ) : unitary (cylSpace Lx →L[ℂ] cylSpace Lx) :=
  (List.range' 1 m).foldl (fun acc (k : ℕ) ↦ cylUMove N (k : ZMod Lx) * acc) 1
/-- Full bulk sweep $\mathcal{U}_{\mathrm{bulk}} := \mathcal{U}_{L_x-2, L_x-1} \cdots
$\mathcal{U}_{\bar 0, 1}$. -/
noncomputable def cylUBulk (N : ℕ) : unitary (cylSpace Lx →L[ℂ] cylSpace Lx) :=
  cylUBulkPrefix N (Lx - 1)
/-- Closing movement unitary $\mathcal{U}_{0, \bar 0}$ (L1595). -/
noncomputable def cylUZeroBarZero (N : ℕ) : unitary (cylSpace Lx →L[ℂ] cylSpace Lx) :=
  lpShiftMove N Sum.inr (fun j ↦ Sum.inl (1, j))
/-- Closing movement unitary $\mathcal{U}_{L_x - 1, 0}$ (L1597). -/
noncomputable def cylULxMinusOneZero (N : ℕ) : unitary (cylSpace Lx →L[ℂ] cylSpace Lx) :=
  lpShiftMove N (fun j ↦ Sum.inl (0, j)) (fun j ↦ Sum.inr (j - 1))
/-- Finish unitary $\mathcal{U}_f := \mathcal{U}_s^{\dagger} \mathcal{U}_{L_x - 1, 0}
\mathcal{U}_{0, \bar 0}$ (L1600). -/
noncomputable def cylUFinish (N : ℕ) : unitary (cylSpace Lx →L[ℂ] cylSpace Lx) :=
  star (cylUStart N) * cylULxMinusOneZero N * cylUZeroBarZero N
/-- Full cylinder duality unitary $\mathcal{U} := \mathcal{U}_f \mathcal{U}_{\mathrm{bulk}}
\mathcal{U}_s$ (Eq. (L1341)). -/
noncomputable def cylU (N : ℕ) : unitary (cylSpace Lx →L[ℂ] cylSpace Lx) :=
  cylUFinish N * cylUBulk N * cylUStart N
/-- Finite vertical-window truncation of $\tilde H_c[g]$ (Eq. (L1348–1349)) on `[-R, R]`. -/
noncomputable def cylLocalHam [NeZero Lx] (R : ℕ) (g : ℝ) : cylSpace Lx →L[ℂ] cylSpace Lx :=
  ∑ i : ZMod Lx, ∑ j ∈ lpWindow R, ((g⁻¹ : ℂ) • cylExtPlaquette (i, j) + (g : ℂ) • cylX (i, j))

end CylinderCarriersAndUnitaries

section CylinderStabilizationAndDuality

variable {Lx : ℕ}

private abbrev cylCol (k : ZMod Lx) (j : ℤ) : CylSite Lx := Sum.inl (k, j)
private lemma cylCol_inj (k : ZMod Lx) : Function.Injective (cylCol (Lx := Lx) k) :=
  fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
private lemma cylAnc_inj : Function.Injective (Sum.inr : ℤ → CylSite Lx) := Sum.inr_injective
private lemma cylAnc_ne_col (k : ZMod Lx) (a b : ℤ) : (Sum.inr a : CylSite Lx) ≠ Sum.inl (k, b) :=
  by simp
private lemma cylCol_ne_anc (k : ZMod Lx) (a b : ℤ) : (Sum.inl (k, a) : CylSite Lx) ≠ Sum.inr b :=
  by simp
private lemma cylCol_ne {k₁ k₂ : ZMod Lx} (hk : k₁ ≠ k₂) (a b : ℤ) :
    (Sum.inl (k₁, a) : CylSite Lx) ≠ Sum.inl (k₂, b) :=
  fun h ↦ hk (Prod.mk.inj (Sum.inl.inj h)).1
private lemma cyl_zero_ne_one (hLx : 3 ≤ Lx) : (0 : ZMod Lx) ≠ 1 := fun h ↦ by
  have := congr_arg ZMod.val h
  rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)] at this; omega
private lemma cyl_val_one (hLx : 3 ≤ Lx) : (1 : ZMod Lx).val = 1 := by
  rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
private lemma cyl_natCast_ne {a b : ℕ} (ha : a < Lx) (hb : b < Lx) (hab : a ≠ b) :
    (a : ZMod Lx) ≠ (b : ZMod Lx) := fun h ↦ by
  have := congr_arg ZMod.val h; rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  exact hab this
private lemma cylX_word (q : ZMod Lx × ℤ) :
    cylX q = lpPauliXProdOp {Sum.inl q} * lpPauliZProdOp ∅ := by simp [cylX_def]
private lemma cylBare_word (q : ZMod Lx × ℤ) :
    cylBarePlaquette q = lpPauliXProdOp ∅ * lpPauliZProdOp (cylPlaqSupport q) := by
  simp [cylBarePlaquette_def]
private lemma cyl_not_mem_s {s : CylSite Lx} {f : ℤ → CylSite Lx} (h : ∀ a, s ≠ f a) :
    ∀ q ∈ ({s} : Finset (CylSite Lx)), ∀ a, q ≠ f a := fun q hq a ↦ by
  rw [Finset.mem_singleton.mp hq]; exact h a
private lemma cylZ_pair_of_ne {a b : CylSite Lx} (hab : a ≠ b) :
    lpPauliZOp a * lpPauliZOp b = lpPauliZProdOp {a, b} := by
  rw [← lpPauliZProdOp_singleton, ← lpPauliZProdOp_singleton, lpPauliZProdOp_mul]
  congr 1; ext s; by_cases h1 : s = a <;> by_cases h2 : s = b <;>
    simp [Finset.mem_symmDiff, h1, h2, hab, hab.symm]
private lemma cylZ_pair_eq (i : ZMod Lx) (j : ℤ) :
    cylZ (Lx := Lx) (i, j) * cylZ (i, j + 1) =
      lpPauliZProdOp {Sum.inl (i, j), Sum.inl (i, j + 1)} :=
  cylZ_pair_of_ne (fun h ↦ by simp at h)
private lemma cylAncZ_pair_eq (j : ℤ) :
    cylAncZ (Lx := Lx) j * cylAncZ (j - 1) = lpPauliZProdOp {Sum.inr j, Sum.inr (j - 1)} :=
  cylZ_pair_of_ne (fun h ↦ by simp at h; omega)
private lemma cylPlaqSupport_eq (i : ZMod Lx) (j : ℤ) :
    cylPlaqSupport (Lx := Lx) (i, j) =
      {Sum.inl (i, j), Sum.inl (i, j + 1)} ∪ {Sum.inl (i + 1, j), Sum.inl (i + 1, j + 1)} := by
  ext s; simp only [cylPlaqSupport, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk_add_mk, add_zero]; tauto
private lemma cylPlaqSupport_symmDiff_right (hLx : 3 ≤ Lx) (i : ZMod Lx) (j : ℤ) :
    symmDiff (cylPlaqSupport (Lx := Lx) (i, j)) {Sum.inl (i + 1, j), Sum.inl (i + 1, j + 1)} =
      {Sum.inl (i, j), Sum.inl (i, j + 1)} := by
  have hi1 : i ≠ i + 1 := fun h ↦ (cyl_zero_ne_one hLx).symm (by linear_combination -h)
  ext s; rcases s with ⟨x, y⟩ | a
  · simp only [Finset.mem_symmDiff, cylPlaqSupport_eq, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Sum.inl.injEq, Prod.mk.injEq]
    by_cases hx0 : x = i <;> by_cases hx1 : x = i + 1 <;> simp [hx0, hx1, hi1, hi1.symm]; tauto
  · simp [Finset.mem_symmDiff, cylPlaqSupport]
private lemma cyl_pair_eq_barePlaquette (hLx : 3 ≤ Lx) (i : ZMod Lx) (j : ℤ) :
    lpPauliZProdOp (symmDiff {Sum.inl (i, j), Sum.inl (i, j - 1)}
      {Sum.inl (i - 1, j), Sum.inl (i - 1, j - 1)}) =
      cylBarePlaquette (Lx := Lx) (i - 1, j - 1) := by
  have hi1 : i ≠ i - 1 := fun h ↦ (cyl_zero_ne_one hLx).symm (by linear_combination h)
  rw [cylBarePlaquette_def]; congr 1; ext s; rcases s with ⟨x, y⟩ | a
  · simp only [Finset.mem_symmDiff, cylPlaqSupport_eq, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, sub_add_cancel, Sum.inl.injEq, Prod.mk.injEq]
    by_cases hx0 : x = i <;> by_cases hx1 : x = i - 1 <;> simp [hx0, hx1, hi1, hi1.symm] <;> tauto
  · simp [Finset.mem_symmDiff, cylPlaqSupport]
private lemma cylPlaqSupport_not_anc (q : ZMod Lx × ℤ) :
    ∀ s ∈ cylPlaqSupport (Lx := Lx) q, ∀ a, s ≠ Sum.inr a := fun s hs a ↦ by
  simp only [cylPlaqSupport, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp
private lemma cylPlaqSupport_not_col (q : ZMod Lx × ℤ) {k : ZMod Lx} (h1 : k ≠ q.1)
    (h2 : k ≠ q.1 + 1) : ∀ s ∈ cylPlaqSupport (Lx := Lx) q, ∀ a, s ≠ Sum.inl (k, a) := by
  intro s hs a h; simp only [cylPlaqSupport, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> apply cylCol_ne _ _ _ h.symm <;> simp [h1, h2]
private lemma cylPair_not_col {k₁ k₂ : ZMod Lx} (hk : k₁ ≠ k₂) (a b : ℤ) :
    ∀ s ∈ ({Sum.inl (k₁, a), Sum.inl (k₁, b)} : Finset (CylSite Lx)), ∀ c, s ≠ Sum.inl (k₂, c) :=
  fun s hs c h ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> exact cylCol_ne hk _ _ h
private lemma cylPair_not_anc (k : ZMod Lx) (a b : ℤ) :
    ∀ s ∈ ({Sum.inl (k, a), Sum.inl (k, b)} : Finset (CylSite Lx)), ∀ c, s ≠ Sum.inr c :=
  fun s hs c ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl <;> simp
private lemma cylAncPair_not_col (k : ZMod Lx) (a b : ℤ) :
    ∀ s ∈ ({Sum.inr a, Sum.inr b} : Finset (CylSite Lx)), ∀ c, s ≠ Sum.inl (k, c) :=
  fun s hs c ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl <;> simp

private lemma conj_shift_cylX_disjoint {N : ℕ} (f g : ℤ → CylSite Lx)
    (hf : Function.Injective f) (hfg : ∀ a b, f a ≠ g b) {i : ZMod Lx} {j : ℤ}
    (hf' : ∀ a, Sum.inl (i, j) ≠ f a) (hg' : ∀ a, Sum.inl (i, j) ≠ g a) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (lpShiftMove N f g) (cylX (i, j)) = cylX (i, j) := by
  conv_lhs => arg 2; rw [cylX_word]
  rw [conjStarAlgAut_lpShiftMove_disjoint f g hf hfg (cyl_not_mem_s hf') (cyl_not_mem_s hg')
    (by simp), ← cylX_word]
private lemma conj_shift_cylBare_disjoint {N : ℕ} (f g : ℤ → CylSite Lx)
    (hf : Function.Injective f) (hfg : ∀ a b, f a ≠ g b) {q : ZMod Lx × ℤ}
    (hqf : ∀ s ∈ cylPlaqSupport (Lx := Lx) q, ∀ a, s ≠ f a) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (lpShiftMove N f g) (cylBarePlaquette q) = cylBarePlaquette q := by
  conv_lhs => arg 2; rw [cylBare_word]
  rw [conjStarAlgAut_lpShiftMove_disjoint f g hf hfg (by simp) (by simp) hqf, ← cylBare_word]
private lemma conj_shift_cylX_targetX {N : ℕ} (f : ℤ → CylSite Lx)
    (hf : Function.Injective f) {k : ZMod Lx} (hfk : ∀ a b, f a ≠ Sum.inl (k, b))
    {j : ℤ} (hj : j.natAbs + 2 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (lpShiftMove N f (cylCol k)) (cylX (k, j)) =
      cylX (k, j) * lpPauliZProdOp {f j, f (j - 1)} := by
  conv_lhs => arg 2; rw [cylX_word, ← insert_empty_eq (Sum.inl (k, j))]
  rw [conjStarAlgAut_lpShiftMove_targetX f (cylCol k) hf (cylCol_inj k) hfk hj (by simp) (by simp)
    (by simp), insert_empty_eq, lpEmpty_symmDiff, lpPauliXProdOp_singleton, ← cylX_def]
private lemma conj_shift_cylX_mul_z_disjoint {N : ℕ} (f g : ℤ → CylSite Lx)
    (hf : Function.Injective f) (hfg : ∀ a b, f a ≠ g b) {i : ZMod Lx} {j : ℤ}
    {sz : Finset (CylSite Lx)} (hf' : ∀ a, Sum.inl (i, j) ≠ f a)
    (hg' : ∀ a, Sum.inl (i, j) ≠ g a) (hsz : ∀ s ∈ sz, ∀ a, s ≠ f a) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (lpShiftMove N f g) (cylX (i, j) * lpPauliZProdOp sz) =
      cylX (i, j) * lpPauliZProdOp sz := by
  conv_lhs => arg 2; arg 1; rw [cylX_def, ← lpPauliXProdOp_singleton]
  rw [conjStarAlgAut_lpShiftMove_disjoint f g hf hfg (cyl_not_mem_s hf') (cyl_not_mem_s hg') hsz,
    lpPauliXProdOp_singleton, ← cylX_def]


/-- Stage 1 stabilization (`H^{D_R, 0; D_R, 0bar}_c`): action of `cylUStart N`. -/
lemma conjStarAlgAut_cylUStart_cylExtPlaquette_zero (hLx : 3 ≤ Lx) {N : ℕ} {j : ℤ}
    (hj : j.natAbs + 1 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUStart N) (cylExtPlaquette (0, j)) = cylAncX j * cylZ (0, j) * cylZ (0, j + 1) := by
  have hjW : j ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  rw [cylUStart_eq (cyl_zero_ne_one hLx), cylExtPlaquette_eq_lpPauliZProdOp, cylExtPlaqSupport,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← one_mul (lpPauliZProdOp _),
    ← lpPauliXProdOp_empty, conjStarAlgAut_lpCzHadamard_z Sum.inr (cylCol 1) cylAnc_inj
    (cylAnc_ne_col 1) hjW (by simp) (by simp) (cylPlaqSupport_not_anc (0, j)), insert_empty_eq,
    lpPauliXProdOp_singleton, ← cylAncX_def, ← zero_add (1 : ZMod Lx),
    cylPlaqSupport_symmDiff_right hLx 0 j, ← cylZ_pair_eq, ← mul_assoc]

lemma conjStarAlgAut_cylUStart_cylExtPlaquette_of_ne_zero (hLx : 3 ≤ Lx) {N : ℕ} {i : ZMod Lx}
    (hi : i ≠ 0) (j : ℤ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUStart N) (cylExtPlaquette (i, j)) = cylBarePlaquette (i, j) := by
  rw [cylUStart_eq (cyl_zero_ne_one hLx), cylExtPlaquette_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hi), cylBare_word,
    conjStarAlgAut_lpCzHadamard_disjoint Sum.inr (cylCol 1) (cylAnc_ne_col 1) (by simp) (by simp)
    (cylPlaqSupport_not_anc (i, j)), lpPauliXProdOp_empty, one_mul]

lemma conjStarAlgAut_cylUStart_cylX_one (hLx : 3 ≤ Lx) {N : ℕ} {j : ℤ}
    (hj : j.natAbs + 1 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N) (cylX (1, j)) =
      cylX (1, j) * cylAncZ j * cylAncZ (j - 1) := by
  have hjW : j ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  have hjmW : j - 1 ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  rw [cylUStart_eq (cyl_zero_ne_one hLx)]
  conv_lhs => arg 2; rw [cylX_word]
  have h := conjStarAlgAut_lpCzHadamard_targetX (Λ := CylSite Lx) Sum.inr
    (fun y ↦ Sum.inl ((1 : ZMod Lx), y)) (cylCol_inj 1) (cylAnc_ne_col 1) hjW hjmW
    (sx := ∅) (sz := ∅) (by simp) (by simp) (by simp)
  rw [lpEmpty_symmDiff, insert_empty_eq] at h
  rw [h, lpPauliXProdOp_singleton, ← cylX_def, ← cylAncZ_pair_eq, ← mul_assoc]

lemma conjStarAlgAut_cylUStart_cylX_of_ne_one (hLx : 3 ≤ Lx) {N : ℕ} {i : ZMod Lx} (hi : i ≠ 1)
    (j : ℤ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N) (cylX (i, j)) =
      cylX (i, j) := by
  rw [cylUStart_eq (cyl_zero_ne_one hLx)]
  conv_lhs => arg 2; rw [cylX_word]
  rw [conjStarAlgAut_lpCzHadamard_disjoint Sum.inr (cylCol 1) (cylAnc_ne_col 1)
    (cyl_not_mem_s (cylCol_ne_anc i j)) (cyl_not_mem_s (cylCol_ne hi j)) (by simp), ← cylX_word]

lemma conjStarAlgAut_cylUStart_cylAncZ (hLx : 3 ≤ Lx) {N : ℕ} {j : ℤ} (hj : j.natAbs + 1 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N) (cylAncZ j) =
      cylAncX j * lpPauliZProdOp {Sum.inl (1, j), Sum.inl (1, j + 1)} := by
  have hjW : j ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  rw [cylUStart_eq (cyl_zero_ne_one hLx), cylAncZ_def, ← lpPauliZProdOp_singleton,
    ← one_mul (lpPauliZProdOp _), ← lpPauliXProdOp_empty]
  have h := conjStarAlgAut_lpCzHadamard_z (Λ := CylSite Lx) Sum.inr (cylCol 1) cylAnc_inj
    (cylAnc_ne_col 1) hjW (sx := ∅) (sz := ∅) (by simp) (by simp) (by simp)
  rw [insert_empty_eq, lpEmpty_symmDiff] at h; rw [h, lpPauliXProdOp_singleton, ← cylAncX_def]

/-- Stage 1 stabilization (`H^{D_L, 0bar; D_R, 0bar}_c`): action of `cylUStartPrime N`. -/
lemma conjStarAlgAut_cylUStartPrime_cylExtPlaquette (hLx : 3 ≤ Lx) {N : ℕ} (i : ZMod Lx) {j : ℤ}
    (hj : j.natAbs + 1 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUStartPrime N) (cylExtPlaquette (i, j)) =
      if i = 0 then cylAncX j else cylBarePlaquette (i, j) := by
  have hjW : j ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  rw [cylUStartPrime_eq_flip_mul_start, lpConj_mul]; by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte]; rw [conjStarAlgAut_cylUStart_cylExtPlaquette_zero hLx hj,
      mul_assoc, cylZ_pair_eq, cylAncX_def, ← lpPauliXProdOp_singleton,
      ← insert_empty_eq (Sum.inr j), cylUFlip, cylUFlipEdges, conjStarAlgAut_lpShiftCz_left _
      (cylCol 0) cylAnc_inj (cylAnc_ne_col 0) hjW (by simp) (by simp), symmDiff_self,
      Finset.bot_eq_empty, lpPauliZProdOp_empty, mul_one, insert_empty_eq, lpPauliXProdOp_singleton,
      ← cylAncX_def]
  · simp only [hi, ↓reduceIte]; rw [conjStarAlgAut_cylUStart_cylExtPlaquette_of_ne_zero hLx hi j,
      cylUFlip, cylUFlipEdges, cylBare_word, conjStarAlgAut_lpShiftCz_disjoint Sum.inr (cylCol 0)
      (cylAnc_ne_col 0) (by simp) (by simp), lpPauliXProdOp_empty, one_mul]

lemma conjStarAlgAut_cylUStartPrime_cylX (hLx : 3 ≤ Lx) {N : ℕ} (i : ZMod Lx) {j : ℤ}
    (hj : j.natAbs + 1 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStartPrime N) (cylX (i, j)) =
      if i = 0 ∨ i = 1 then cylX (i, j) * cylAncZ j * cylAncZ (j - 1) else cylX (i, j) := by
  have hjW : j ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  have hjmW : j - 1 ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  rw [cylUStartPrime_eq_flip_mul_start, lpConj_mul]; by_cases hi0 : i = 0
  · subst hi0; simp only [true_or, ↓reduceIte]
    rw [conjStarAlgAut_cylUStart_cylX_of_ne_one hLx (cyl_zero_ne_one hLx) j, cylUFlip,
      cylUFlipEdges]
    conv_lhs => arg 2; rw [cylX_word, ← insert_empty_eq (Sum.inl ((0 : ZMod Lx), j))]
    rw [conjStarAlgAut_lpShiftCz_right Sum.inr (cylCol 0) (cylCol_inj 0) (cylAnc_ne_col 0) hjW
      hjmW (by simp) (by simp), lpEmpty_symmDiff, insert_empty_eq, lpPauliXProdOp_singleton,
      ← cylX_def, ← cylAncZ_pair_eq, ← mul_assoc]
  · by_cases hi1 : i = 1
    · subst hi1; simp only [or_true, ↓reduceIte]; rw [conjStarAlgAut_cylUStart_cylX_one hLx hj,
        mul_assoc, cylAncZ_pair_eq, cylUFlip, cylUFlipEdges]
      conv_lhs => arg 2; arg 1; rw [cylX_def, ← lpPauliXProdOp_singleton]
      rw [conjStarAlgAut_lpShiftCz_disjoint Sum.inr (cylCol 0) (cylAnc_ne_col 0)
        (cyl_not_mem_s (cylCol_ne_anc _ _))
        (cyl_not_mem_s (cylCol_ne (cyl_zero_ne_one hLx).symm _)), lpPauliXProdOp_singleton,
        ← cylX_def, ← cylAncZ_pair_eq, ← mul_assoc]
    · simp only [hi0, hi1, or_self, ↓reduceIte]
      rw [conjStarAlgAut_cylUStart_cylX_of_ne_one hLx hi1 j, cylUFlip, cylUFlipEdges]
      conv_lhs => arg 2; rw [cylX_word]
      rw [conjStarAlgAut_lpShiftCz_disjoint Sum.inr (cylCol 0) (cylAnc_ne_col 0)
        (cyl_not_mem_s (cylCol_ne_anc _ _)) (cyl_not_mem_s (cylCol_ne hi0 _)), ← cylX_word]

private lemma cylUBulkPrefix_succ (N m : ℕ) :
    cylUBulkPrefix (Lx := Lx) N (m + 1) =
      cylUMove N ((m + 1 : ℕ) : ZMod Lx) * cylUBulkPrefix N m := by
  rw [cylUBulkPrefix, cylUBulkPrefix, List.range'_concat, List.foldl_append]; simp [add_comm]

private lemma cylUMove_hfg (hLx : 3 ≤ Lx) (k : ZMod Lx) :
    ∀ a b, (Sum.inl (k, a) : CylSite Lx) ≠ Sum.inl (k + 1, b) := fun a b ↦
  cylCol_ne (fun h ↦ (cyl_zero_ne_one hLx).symm (by linear_combination -h)) a b

private lemma cylUMove_barePlaquette_eq (hLx : 3 ≤ Lx) (N : ℕ) (k : ZMod Lx) {j : ℤ}
    (hj : j.natAbs + 2 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUMove N k) (cylBarePlaquette (k, j)) = cylX (k, j) := by
  have hz := conjStarAlgAut_lpShiftMove_zPair (N := N) (cylCol k) (cylCol (k + 1)) (cylCol_inj k)
    (cylUMove_hfg hLx k) hj (sx := ∅) (sz := {Sum.inl (k + 1, j), Sum.inl (k + 1, j + 1)})
    (by simp) (by simp) (cylPair_not_col (fun h ↦
      (cyl_zero_ne_one hLx).symm (by linear_combination h)) j (j + 1))
  rw [symmDiff_self, Finset.bot_eq_empty, lpPauliZProdOp_empty, mul_one, insert_empty_eq,
    lpPauliXProdOp_singleton, ← cylX_def] at hz
  rw [cylUMove, cylBare_word, cylPlaqSupport_eq]; exact hz

private lemma cylUMove_barePlaquette_disjoint (hLx : 3 ≤ Lx) (N : ℕ) (k i : ZMod Lx) (h1 : k ≠ i)
    (h2 : k ≠ i + 1) (j : ℤ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUMove N k) (cylBarePlaquette (i, j)) = cylBarePlaquette (i, j) :=
  conj_shift_cylBare_disjoint _ _ (cylCol_inj k) (cylUMove_hfg hLx k)
    (cylPlaqSupport_not_col (i, j) h1 h2)

private lemma cylUMove_cylX_disjoint (hLx : 3 ≤ Lx) (N : ℕ) (k i : ZMod Lx) (h1 : i ≠ k)
    (h2 : i ≠ k + 1) (j : ℤ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUMove N k) (cylX (i, j)) =
      cylX (i, j) :=
  conj_shift_cylX_disjoint _ _ (cylCol_inj k) (cylUMove_hfg hLx k) (cylCol_ne h1 j)
    (cylCol_ne h2 j)

private lemma cylUMove_cylX_pair_step (hLx : 3 ≤ Lx) (N : ℕ) (k : ZMod Lx) {j : ℤ}
    (hj : j.natAbs + 2 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUMove N k)
      (cylX (k, j) * lpPauliZProdOp {Sum.inl (k - 1, j), Sum.inl (k - 1, j - 1)}) =
      cylBarePlaquette (k - 1, j - 1) := by
  have hk1 : k - 1 ≠ k := fun h ↦ cyl_zero_ne_one hLx (by linear_combination h)
  rw [cylUMove, cylX_def, ← lpPauliXProdOp_singleton, ← insert_empty_eq (Sum.inl (k, j)),
    conjStarAlgAut_lpShiftMove_x (cylCol k) (cylCol (k + 1)) (cylCol_inj k) (cylUMove_hfg hLx k)
    hj (by simp) (by simp) (cylPair_not_col hk1 j (j - 1)), lpPauliXProdOp_empty, one_mul,
    cyl_pair_eq_barePlaquette hLx k j]

private lemma cylUMove_cylX_target (hLx : 3 ≤ Lx) (N : ℕ) (k : ZMod Lx) {j : ℤ}
    (hj : j.natAbs + 2 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUMove N k) (cylX (k + 1, j)) =
      cylX (k + 1, j) * lpPauliZProdOp {Sum.inl (k, j), Sum.inl (k, j - 1)} :=
  conj_shift_cylX_targetX (cylCol k) (cylCol_inj k) (cylUMove_hfg hLx k) hj

private lemma cyl_succ_ne_zero [NeZero Lx] {m : ℕ} (hm : m + 1 < Lx) :
    ((m + 1 : ℕ) : ZMod Lx) ≠ 0 := by
  simpa using @cyl_natCast_ne Lx (m + 1) 0 hm (NeZero.pos Lx) (by omega)

private lemma cyl_zmod_succ_eq_zero [NeZero Lx] {i : ZMod Lx} (hi : i.val + 1 = Lx) :
    i + 1 = 0 := by
  rw [← ZMod.natCast_zmod_val i, show (i.val : ZMod Lx) + 1 = ((i.val + 1 : ℕ) : ZMod Lx) by
    push_cast; ring, hi, ZMod.natCast_self]

lemma conjStarAlgAut_cylUBulkPrefix_cylExtPlaquette (hLx : 3 ≤ Lx) (N m : ℕ) (hm : m < Lx)
    (i : ZMod Lx) {j : ℤ} (hj : j.natAbs + 2 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUBulkPrefix N m * cylUStart N) (cylExtPlaquette (i, j)) =
      if i = 0 then cylAncX j * cylZ (0, j) * cylZ (0, j + 1)
      else if i.val ≤ m then cylX (i, j) else cylBarePlaquette (i, j) := by
  have : NeZero Lx := ⟨by omega⟩
  induction m with
  | zero =>
      rw [cylUBulkPrefix, List.range'_zero, List.foldl_nil, one_mul]; by_cases hi : i = 0
      · subst hi; simpa using conjStarAlgAut_cylUStart_cylExtPlaquette_zero hLx (N := N) (by omega)
      · have hpos : ¬ i.val ≤ 0 := fun h0 ↦ hi ((ZMod.val_eq_zero i).mp (Nat.eq_zero_of_le_zero h0))
        simpa [hi, hpos] using conjStarAlgAut_cylUStart_cylExtPlaquette_of_ne_zero hLx hi j
  | succ m ih =>
      rw [cylUBulkPrefix_succ, mul_assoc, lpConj_mul, ih (by omega)]
      set k : ZMod Lx := ((m + 1 : ℕ) : ZMod Lx)
      have hk_val : k.val = m + 1 := ZMod.val_natCast_of_lt hm
      have hk1_eq : k + 1 = ((m + 2 : ℕ) : ZMod Lx) := by push_cast [k]; ring
      have hk0 : k ≠ 0 := cyl_succ_ne_zero hm
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte]
        rw [mul_assoc, cylZ_pair_eq, cylAncX_def, ← lpPauliXProdOp_singleton, cylUMove,
          conjStarAlgAut_lpShiftMove_disjoint (cylCol k) (cylCol (k + 1)) (cylCol_inj k)
          (cylUMove_hfg hLx k) (cyl_not_mem_s (cylAnc_ne_col _ _))
          (cyl_not_mem_s (cylAnc_ne_col _ _)) (cylPair_not_col hk0.symm j (j + 1)),
          lpPauliXProdOp_singleton, ← cylAncX_def, ← cylZ_pair_eq, ← mul_assoc]
      · simp only [hi0, ↓reduceIte]; by_cases him : i.val ≤ m
        · have hik : i ≠ k := fun h ↦ by have := congr_arg ZMod.val h; rw [hk_val] at this; omega
          have hik1 : i ≠ k + 1 := fun h ↦ by
            by_cases hm2 : m + 2 < Lx
            · have hk1 : (k + 1).val = m + 2 := by rw [hk1_eq, ZMod.val_natCast_of_lt hm2]
              have := congr_arg ZMod.val h; rw [hk1] at this; omega
            · exact hi0 (h.trans (by rw [hk1_eq, show m + 2 = Lx by omega, ZMod.natCast_self]))
          simp only [him, ↓reduceIte, show i.val ≤ m + 1 by omega]
          exact cylUMove_cylX_disjoint hLx N k i hik hik1 j
        · by_cases him1 : i.val ≤ m + 1
          · obtain rfl : k = i := (ZMod.val_injective Lx (by rw [hk_val]; omega)).symm
            simp only [him, ↓reduceIte, him1]; exact cylUMove_barePlaquette_eq hLx N k hj
          · have hlt1 : k ≠ i := fun h ↦ by have := congr_arg ZMod.val h; rw [hk_val] at this; omega
            have hlt2 : k ≠ i + 1 := fun h ↦ by
              by_cases hiL : i.val + 1 < Lx
              · have hval : (i + 1).val = i.val + 1 := by
                  rw [ZMod.val_add, cyl_val_one hLx, Nat.mod_eq_of_lt hiL]
                have := congr_arg ZMod.val h; rw [hk_val, hval] at this; omega
              · exact hk0 (h.trans (cyl_zmod_succ_eq_zero (by have := ZMod.val_lt i; omega)))
            simp only [him, ↓reduceIte, him1]
            exact cylUMove_barePlaquette_disjoint hLx N k i hlt1 hlt2 j

lemma conjStarAlgAut_cylUBulkPrefix_cylX (hLx : 3 ≤ Lx) (N m : ℕ) (hm : m < Lx) (i : ZMod Lx)
    {j : ℤ} (hj : j.natAbs + 2 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUBulkPrefix N m * cylUStart N) (cylX (i, j)) =
      if i = 1 then
        if m = 0 then cylX (1, j) * cylAncZ j * cylAncZ (j - 1)
        else lpPauliZProdOp {Sum.inr j, Sum.inr (j - 1), Sum.inl (1, j), Sum.inl (1, j - 1)}
      else if i = ((m + 1 : ℕ) : ZMod Lx) then
        cylX (i, j) * lpPauliZProdOp {Sum.inl ((m : ZMod Lx), j), Sum.inl ((m : ZMod Lx), j - 1)}
      else if 2 ≤ i.val ∧ i.val ≤ m then cylBarePlaquette (i - 1, j - 1)
      else cylX (i, j) := by
  have : NeZero Lx := ⟨by omega⟩
  induction m with
  | zero =>
      rw [cylUBulkPrefix, List.range'_zero, List.foldl_nil, one_mul]; by_cases hi1 : i = 1
      · subst hi1; simpa using conjStarAlgAut_cylUStart_cylX_one hLx (N := N) (j := j) (by omega)
      · simp only [hi1, ↓reduceIte, show i ≠ ((0 + 1 : ℕ) : ZMod Lx) by simpa using hi1,
          show ¬ (2 ≤ i.val ∧ i.val ≤ 0) by omega]
        exact conjStarAlgAut_cylUStart_cylX_of_ne_one hLx hi1 j
  | succ m ih =>
      rw [cylUBulkPrefix_succ, mul_assoc, lpConj_mul, ih (by omega)]
      set k : ZMod Lx := ((m + 1 : ℕ) : ZMod Lx)
      have hk_val : k.val = m + 1 := ZMod.val_natCast_of_lt hm
      have hk1_eq : k + 1 = ((m + 2 : ℕ) : ZMod Lx) := by push_cast [k]; ring
      by_cases hi1 : i = 1
      · subst hi1; simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        by_cases hm0 : m = 0
        · subst hm0; have hk1' : k = 1 := by simp [k]
          simp only [↓reduceIte]; rw [mul_assoc, cylAncZ_pair_eq, cylUMove, hk1']
          conv_lhs => arg 2; arg 1; rw [cylX_def, ← lpPauliXProdOp_singleton,
            ← insert_empty_eq (Sum.inl ((1 : ZMod Lx), j))]
          rw [conjStarAlgAut_lpShiftMove_x (cylCol 1) (cylCol (1 + 1)) (cylCol_inj 1)
            (cylUMove_hfg hLx 1) hj (by simp) (by simp) (cylAncPair_not_col 1 j (j - 1)),
            lpPauliXProdOp_empty, one_mul]
          congr 1; ext s; rcases s with ⟨x, y⟩ | a
          · by_cases hx : x = 1; · subst hx; by_cases h1 : y = j <;> by_cases h2 : y = j - 1 <;>
              simp [Finset.mem_symmDiff, h1, h2]
            · simp [Finset.mem_symmDiff, hx]
          · by_cases h1 : a = j <;> by_cases h2 : a = j - 1 <;> simp [Finset.mem_symmDiff, h1, h2]
        · have hk_ne1 : k ≠ 1 := fun h ↦ by
            have := congr_arg ZMod.val h; rw [hk_val, cyl_val_one hLx] at this; omega
          simp only [hm0, ↓reduceIte]; rw [cylUMove]
          conv_lhs => arg 2; rw [← one_mul (lpPauliZProdOp _), ← lpPauliXProdOp_empty]
          rw [conjStarAlgAut_lpShiftMove_disjoint (cylCol k) (cylCol (k + 1)) (cylCol_inj k)
            (cylUMove_hfg hLx k) (by simp) (by simp) (fun s hs a ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with rfl | rfl | rfl | rfl <;>
                first | exact cylAnc_ne_col _ _ _ | exact cylCol_ne hk_ne1.symm _ _),
            lpPauliXProdOp_empty, one_mul]
      · simp only [hi1, ↓reduceIte]
        conv_rhs => rw [show ((m + 1 + 1 : ℕ) : ZMod Lx) = k + 1 by push_cast [k]; ring]
        have hkm1 : k - 1 = (m : ZMod Lx) := by simp [k]
        by_cases hik : i = k
        · subst hik
          have hk_ne_k1 : k ≠ k + 1 := fun h ↦ (cyl_zero_ne_one hLx).symm (by linear_combination -h)
          have hk_val_ne1 : k.val ≠ 1 := fun h ↦
            hi1 (ZMod.val_injective Lx (by rw [h, cyl_val_one hLx]))
          simp only [↓reduceIte, hk_ne_k1, show 2 ≤ k.val ∧ k.val ≤ m + 1 by omega, and_self]
          rw [← hkm1]; exact cylUMove_cylX_pair_step hLx N k hj
        · by_cases hik1 : i = k + 1
          · subst hik1
            have hnot_in : ¬ (2 ≤ (k + 1).val ∧ (k + 1).val ≤ m) := by
              intro h; by_cases hm2 : m + 2 < Lx
              · have hv : (k + 1).val = m + 2 := by rw [hk1_eq, ZMod.val_natCast_of_lt hm2]
                omega
              · have h0 : k + 1 = 0 := by rw [hk1_eq, show m + 2 = Lx by omega, ZMod.natCast_self]
                rw [h0, ZMod.val_zero] at h; omega
            simp only [hik, ↓reduceIte, hnot_in]; exact cylUMove_cylX_target hLx N k hj
          · simp only [hik, ↓reduceIte, hik1]; by_cases hmid : 2 ≤ i.val ∧ i.val ≤ m
            · have hki1 : k ≠ (i - 1) + 1 := by simpa [sub_add_cancel] using Ne.symm hik
              have hki0 : k ≠ i - 1 := fun h ↦ by
                have hv : (i - 1).val = i.val - 1 := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val i]
                  rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ i.val),
                    ZMod.val_natCast_of_lt (by omega)]
                have := congr_arg ZMod.val h; rw [hk_val, hv] at this; omega
              simp only [hmid, show 2 ≤ i.val ∧ i.val ≤ m + 1 by omega]
              exact cylUMove_barePlaquette_disjoint hLx N k (i - 1) hki0 hki1 (j - 1)
            · have hmid1 : ¬ (2 ≤ i.val ∧ i.val ≤ m + 1) := fun h ↦
                if hval : i.val = m + 1 then hik (ZMod.val_injective Lx (by rw [hk_val, hval]))
                else hmid ⟨h.1, by omega⟩
              simp only [hmid, ↓reduceIte, hmid1]; exact cylUMove_cylX_disjoint hLx N k i hik hik1 j

lemma conjStarAlgAut_cylUBulkPrefix_cylAncZ (hLx : 3 ≤ Lx) (N m : ℕ) (hm : m < Lx) {j : ℤ}
    (hj : j.natAbs + 2 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUBulkPrefix N m * cylUStart N) (cylAncZ j) =
      lpPauliXProdOp (insert (Sum.inr j)
        ((Finset.Ico 1 (m + 1)).image (fun k : ℕ ↦ Sum.inl ((k : ZMod Lx), j)))) *
        lpPauliZProdOp {Sum.inl (((m + 1 : ℕ) : ZMod Lx), j),
          Sum.inl (((m + 1 : ℕ) : ZMod Lx), j + 1)} := by
  have : NeZero Lx := ⟨by omega⟩
  induction m with
  | zero =>
      rw [cylUBulkPrefix, List.range'_zero, List.foldl_nil, one_mul,
        show Finset.Ico 1 (0 + 1) = ∅ by ext; simp, Finset.image_empty, insert_empty_eq,
        lpPauliXProdOp_singleton, ← cylAncX_def, show ((0 + 1 : ℕ) : ZMod Lx) = 1 from Nat.cast_one]
      exact conjStarAlgAut_cylUStart_cylAncZ hLx (N := N) (j := j) (by omega)
  | succ m ih =>
      rw [cylUBulkPrefix_succ, mul_assoc, lpConj_mul, ih (by omega)]
      set k : ZMod Lx := ((m + 1 : ℕ) : ZMod Lx)
      have hk_val : k.val = m + 1 := ZMod.val_natCast_of_lt hm
      have hk1_eq : k + 1 = ((m + 2 : ℕ) : ZMod Lx) := by push_cast [k]; ring
      have hsx (c : ZMod Lx) (hc : ∀ t ∈ Finset.Ico 1 (m + 1), (t : ZMod Lx) ≠ c) :
          ∀ q ∈ insert (Sum.inr j) ((Finset.Ico 1 (m + 1)).image
            (fun t : ℕ ↦ (Sum.inl ((t : ZMod Lx), j) : CylSite Lx))),
            ∀ a, q ≠ Sum.inl (c, a) := fun q hq a h ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact cylAnc_ne_col _ _ _ h
        · rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
          exact hc t ht (Prod.mk.inj (Sum.inl.inj h)).1
      have hc1 : ∀ t ∈ Finset.Ico 1 (m + 1), (t : ZMod Lx) ≠ k := fun t ht h ↦ by
        rw [Finset.mem_Ico] at ht; have := congr_arg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega), hk_val] at this; omega
      have hc2 : ∀ t ∈ Finset.Ico 1 (m + 1), (t : ZMod Lx) ≠ k + 1 := fun t ht h ↦ by
        rw [Finset.mem_Ico] at ht; by_cases hm2 : m + 2 < Lx
        · have hv : (k + 1).val = m + 2 := by rw [hk1_eq, ZMod.val_natCast_of_lt hm2]
          have := congr_arg ZMod.val h; rw [ZMod.val_natCast_of_lt (by omega), hv] at this; omega
        · have h0 : k + 1 = 0 := by rw [hk1_eq, show m + 2 = Lx by omega, ZMod.natCast_self]
          rw [h0] at h; have := congr_arg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
      have h := conjStarAlgAut_lpShiftMove_zPair (N := N) (cylCol k) (cylCol (k + 1)) (cylCol_inj k)
        (cylUMove_hfg hLx k) hj (sz := ∅) (hsx k hc1) (hsx (k + 1) hc2) (by simp)
      rw [Finset.union_empty, lpEmpty_symmDiff] at h
      rw [cylUMove, h, hk1_eq, show Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1))
        by ext t; simp [Finset.mem_Ico], Finset.image_insert, Finset.insert_comm]

private lemma cylUBulkPrefix_one (N : ℕ) : cylUBulkPrefix (Lx := Lx) N 1 = cylUMove N 1 := by
  rw [cylUBulkPrefix_succ, cylUBulkPrefix, List.range'_zero, List.foldl_nil, mul_one, Nat.cast_one]

/-- Stage 2 stabilization (`H^{D_R, 0; D_R, 1}_c`): action of `cylUMove N 1 * cylUStart N`. -/
lemma conjStarAlgAut_cylUMove1_cylUStart_cylExtPlaquette (hLx : 3 ≤ Lx) {N : ℕ} (i : ZMod Lx)
    {j : ℤ} (hj : j.natAbs + 2 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUMove N 1 * cylUStart N) (cylExtPlaquette (i, j)) =
      if i = 0 then cylAncX j * cylZ (0, j) * cylZ (0, j + 1)
      else if i = 1 then cylX (1, j) else cylBarePlaquette (i, j) := by
  have : NeZero Lx := ⟨by omega⟩
  rw [← cylUBulkPrefix_one, conjStarAlgAut_cylUBulkPrefix_cylExtPlaquette hLx N 1 (by omega) i hj]
  by_cases hi0 : i = 0; · subst hi0; simp
  · by_cases hi1 : i = 1
    · subst hi1; simp [hi0, show (1 : ZMod Lx).val ≤ 1 by rw [cyl_val_one hLx]]
    · have hnv : ¬ i.val ≤ 1 := fun h ↦
        hi1 (ZMod.val_injective Lx (by
          have hv0 : i.val ≠ 0 := fun h0 ↦ hi0 ((ZMod.val_eq_zero i).mp h0)
          rw [cyl_val_one hLx]; omega))
      simp [hi0, hi1, hnv]

lemma conjStarAlgAut_cylUMove1_cylUStart_cylX (hLx : 3 ≤ Lx) {N : ℕ} (i : ZMod Lx) {j : ℤ}
    (hj : j.natAbs + 2 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUMove N 1 * cylUStart N) (cylX (i, j)) =
      if i = 1 then
        lpPauliZProdOp {Sum.inr j, Sum.inr (j - 1), Sum.inl (1, j), Sum.inl (1, j - 1)}
      else if i = 2 then cylX (2, j) * lpPauliZProdOp {Sum.inl (1, j), Sum.inl (1, j - 1)}
      else cylX (i, j) := by
  have : NeZero Lx := ⟨by omega⟩
  rw [← cylUBulkPrefix_one, conjStarAlgAut_cylUBulkPrefix_cylX hLx N 1 (by omega) i hj,
    show ((1 + 1 : ℕ) : ZMod Lx) = 2 by norm_num, show ((1 : ℕ) : ZMod Lx) = 1 from Nat.cast_one]
  by_cases hi1 : i = 1; · subst hi1; simp
  · by_cases hi2 : i = 2 <;> simp [hi1, hi2, show ¬ (2 ≤ i.val ∧ i.val ≤ 1) by omega]

/-- Stage 3 stabilization (`H^{D_R, 0; D_R, Lx-1}_c`): full bulk sweep `cylUBulk N * cylUStart N`.
-/
lemma conjStarAlgAut_cylUBulk_cylUStart_cylExtPlaquette (hLx : 3 ≤ Lx) {N : ℕ} (i : ZMod Lx)
    {j : ℤ} (hj : j.natAbs + 2 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUBulk N * cylUStart N) (cylExtPlaquette (i, j)) =
      if i = 0 then cylAncX j * cylZ (0, j) * cylZ (0, j + 1) else cylX (i, j) := by
  have : NeZero Lx := ⟨by omega⟩
  rw [cylUBulk, conjStarAlgAut_cylUBulkPrefix_cylExtPlaquette hLx N (Lx - 1) (by omega) i hj]
  by_cases hi0 : i = 0; · subst hi0; simp
  · have hle : i.val ≤ Lx - 1 := Nat.le_pred_of_lt (ZMod.val_lt i); simp [hi0, hle]

lemma conjStarAlgAut_cylUBulk_cylUStart_cylX (hLx : 3 ≤ Lx) {N : ℕ} (i : ZMod Lx) {j : ℤ}
    (hj : j.natAbs + 2 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUBulk N * cylUStart N) (cylX (i, j)) =
      if i = 1 then
        lpPauliZProdOp {Sum.inr j, Sum.inr (j - 1), Sum.inl (1, j), Sum.inl (1, j - 1)}
      else if i = 0 then
        cylX (0, j) * lpPauliZProdOp {Sum.inl ((-1 : ZMod Lx), j), Sum.inl ((-1 : ZMod Lx), j - 1)}
      else cylBarePlaquette (i - 1, j - 1) := by
  have : NeZero Lx := ⟨by omega⟩
  rw [cylUBulk, conjStarAlgAut_cylUBulkPrefix_cylX hLx N (Lx - 1) (by omega) i hj,
    show (((Lx - 1 + 1 : ℕ) : ZMod Lx)) = 0 by
      rw [show Lx - 1 + 1 = Lx by omega, ZMod.natCast_self],
    show (((Lx - 1 : ℕ) : ZMod Lx)) = -1 by
      rw [Nat.cast_sub (by omega : 1 ≤ Lx), ZMod.natCast_self, zero_sub, Nat.cast_one]]
  by_cases hi1 : i = 1; · subst hi1; simp [show Lx - 1 ≠ 0 by omega]
  · by_cases hi0 : i = 0; · subst hi0; simp [hi1]
    · have h2le : 2 ≤ i.val ∧ i.val ≤ Lx - 1 := by
        have hv0 : i.val ≠ 0 := fun h ↦ hi0 ((ZMod.val_eq_zero i).mp h)
        have hv1 : i.val ≠ 1 := fun h ↦ hi1 (ZMod.val_injective Lx (by rw [h, cyl_val_one hLx]))
        have := ZMod.val_lt i; omega
      simp [hi1, hi0, h2le]

lemma conjStarAlgAut_cylUBulk_cylUStart_cylAncZ (hLx : 3 ≤ Lx) {N : ℕ} {j : ℤ}
    (hj : j.natAbs + 2 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUBulk N * cylUStart N) (cylAncZ j) =
      lpPauliXProdOp (insert (Sum.inr j)
        ((Finset.Ico 1 Lx).image (fun k : ℕ ↦ Sum.inl ((k : ZMod Lx), j)))) *
        lpPauliZProdOp {Sum.inl ((0 : ZMod Lx), j), Sum.inl ((0 : ZMod Lx), j + 1)} := by
  have : NeZero Lx := ⟨by omega⟩
  rw [cylUBulk, conjStarAlgAut_cylUBulkPrefix_cylAncZ hLx N (Lx - 1) (by omega) hj,
    show Lx - 1 + 1 = Lx by omega, ZMod.natCast_self]

/-- Stage 4 stabilization (`H^{D_R, 1/2; D_R, Lx-1}_c`): applying `cylUZeroBarZero N`. -/
lemma conjStarAlgAut_cylUZeroBarZero_bulk_cylExtPlaquette (hLx : 3 ≤ Lx) {N : ℕ} (i : ZMod Lx)
    {j : ℤ} (hj : j.natAbs + 3 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUZeroBarZero N * (cylUBulk N * cylUStart N)) (cylExtPlaquette (i, j)) =
      if i = 0 then
        lpPauliZProdOp {Sum.inr j, Sum.inr (j - 1), Sum.inl (0, j), Sum.inl (0, j + 1)}
      else if i = 1 then cylX (1, j) * cylAncZ j * cylAncZ (j - 1) else cylX (i, j) := by
  rw [lpConj_mul, conjStarAlgAut_cylUBulk_cylUStart_cylExtPlaquette hLx i (by omega)]
  by_cases hi0 : i = 0
  · subst hi0; simp only [↓reduceIte]
    rw [mul_assoc, cylZ_pair_eq, cylAncX_def, ← lpPauliXProdOp_singleton,
      ← insert_empty_eq (Sum.inr j), cylUZeroBarZero, conjStarAlgAut_lpShiftMove_x Sum.inr
      (cylCol 1) cylAnc_inj (cylAnc_ne_col 1) (by omega) (by simp) (by simp)
      (cylPair_not_anc 0 j (j + 1)), lpPauliXProdOp_empty, one_mul]
    congr 1; ext s; rcases s with ⟨x, y⟩ | a
    · by_cases hx0 : x = 0; · subst hx0; by_cases h1 : y = j <;> by_cases h2 : y = j + 1 <;>
        simp [Finset.mem_symmDiff, h1, h2]
      · simp [Finset.mem_symmDiff, hx0]
    · by_cases h1 : a = j <;> by_cases h2 : a = j - 1 <;> simp [Finset.mem_symmDiff, h1, h2]
  · simp only [hi0, ↓reduceIte]; by_cases hi1 : i = 1
    · subst hi1; simp only [↓reduceIte]; rw [cylUZeroBarZero, conj_shift_cylX_targetX Sum.inr
        cylAnc_inj (cylAnc_ne_col 1) (by omega), ← cylAncZ_pair_eq, ← mul_assoc]
    · simp only [hi1, ↓reduceIte]; exact conj_shift_cylX_disjoint Sum.inr (cylCol 1) cylAnc_inj
        (cylAnc_ne_col 1) (cylCol_ne_anc i j) (cylCol_ne hi1 j)

lemma conjStarAlgAut_cylUZeroBarZero_bulk_cylX (hLx : 3 ≤ Lx) {N : ℕ} (i : ZMod Lx) {j : ℤ}
    (hj : j.natAbs + 3 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUZeroBarZero N * (cylUBulk N * cylUStart N)) (cylX (i, j)) =
      if i = 1 then cylAncX (j - 1)
      else if i = 0 then
        cylX (0, j) * lpPauliZProdOp {Sum.inl ((-1 : ZMod Lx), j), Sum.inl ((-1 : ZMod Lx), j - 1)}
      else cylBarePlaquette (i - 1, j - 1) := by
  rw [lpConj_mul, conjStarAlgAut_cylUBulk_cylUStart_cylX hLx i (by omega)]
  by_cases hi1 : i = 1
  · subst hi1; simp only [↓reduceIte]; rw [cylUZeroBarZero]
    have hset : ({Sum.inr j, Sum.inr (j - 1), Sum.inl (1, j), Sum.inl (1, j - 1)} :
        Finset (CylSite Lx)) = {Sum.inr (j - 1), Sum.inr ((j - 1) + 1)} ∪
        {Sum.inl (1, j), Sum.inl (1, j - 1)} := by
      ext s; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, sub_add_cancel]
      tauto
    have hz := conjStarAlgAut_lpShiftMove_zPair (Λ := CylSite Lx) (N := N) Sum.inr (cylCol 1)
      cylAnc_inj (cylAnc_ne_col 1) (j := j - 1) (by omega) (sx := ∅)
      (sz := {Sum.inl (1, j), Sum.inl (1, j - 1)}) (by simp) (by simp)
      (cylPair_not_anc (Lx := Lx) 1 j (j - 1))
    conv_rhs at hz => rw [sub_add_cancel, Finset.pair_comm (Sum.inl (1, j - 1)) _, symmDiff_self,
      Finset.bot_eq_empty, lpPauliZProdOp_empty, mul_one, insert_empty_eq, lpPauliXProdOp_singleton,
      ← cylAncX_def]
    conv_lhs => arg 2; rw [hset, ← one_mul (lpPauliZProdOp _), ← lpPauliXProdOp_empty]
    exact hz
  · simp only [hi1, ↓reduceIte]; by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte]
      exact conj_shift_cylX_mul_z_disjoint Sum.inr (cylCol 1) cylAnc_inj (cylAnc_ne_col 1)
        (cylCol_ne_anc 0 j) (cylCol_ne (cyl_zero_ne_one hLx) j) (cylPair_not_anc (-1) j (j - 1))
    · simp only [hi0, ↓reduceIte]; exact conj_shift_cylBare_disjoint Sum.inr (cylCol 1) cylAnc_inj
        (cylAnc_ne_col 1) (cylPlaqSupport_not_anc (i - 1, j - 1))

lemma conjStarAlgAut_cylUZeroBarZero_bulk_cylAncZ (hLx : 3 ≤ Lx) {N : ℕ} {j : ℤ}
    (hj : j.natAbs + 3 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylUZeroBarZero N * (cylUBulk N * cylUStart N)) (cylAncZ j) =
      lpPauliXProdOp ((Finset.Ico 1 Lx).image (fun k : ℕ ↦ Sum.inl ((k : ZMod Lx), j))) *
        lpPauliZProdOp {Sum.inl ((0 : ZMod Lx), j), Sum.inl ((0 : ZMod Lx), j + 1)} := by
  have : NeZero Lx := ⟨by omega⟩
  rw [lpConj_mul, conjStarAlgAut_cylUBulk_cylUStart_cylAncZ hLx (by omega), cylUZeroBarZero]
  have hIco : (Finset.Ico 1 Lx).image (fun k : ℕ ↦ (Sum.inl ((k : ZMod Lx), j) : CylSite Lx)) =
      insert (Sum.inl ((1 : ZMod Lx), j))
        ((Finset.Ico 2 Lx).image (fun k : ℕ ↦ Sum.inl ((k : ZMod Lx), j))) := by
    rw [show Finset.Ico 1 Lx = insert 1 (Finset.Ico 2 Lx) by
      ext t; simp [Finset.mem_Ico]; omega, Finset.image_insert, Nat.cast_one]
  have hsx1 : ∀ q ∈ (Finset.Ico 2 Lx).image
      (fun k : ℕ ↦ (Sum.inl ((k : ZMod Lx), j) : CylSite Lx)), ∀ a, q ≠ Sum.inr a :=
    fun q hq a h ↦ by rcases Finset.mem_image.mp hq with ⟨_, _, rfl⟩; exact cylCol_ne_anc _ _ _ h
  have hsx2 : ∀ q ∈ (Finset.Ico 2 Lx).image
      (fun k : ℕ ↦ (Sum.inl ((k : ZMod Lx), j) : CylSite Lx)), ∀ a, q ≠ Sum.inl (1, a) := by
    intro q hq a h; rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩; rw [Finset.mem_Ico] at ht
    have := congr_arg ZMod.val (Prod.mk.inj (Sum.inl.inj h)).1
    rw [ZMod.val_natCast_of_lt ht.2, cyl_val_one hLx] at this; omega
  rw [hIco]; exact conjStarAlgAut_lpShiftMove_bothX Sum.inr (cylCol 1) cylAnc_inj (cylCol_inj 1)
    (cylAnc_ne_col 1) (by omega) hsx1 hsx2 (cylPair_not_anc 0 j (j + 1))

private lemma cyl_zmod_zero_insert_ico [NeZero Lx] (j : ℤ) :
    insert (Sum.inl ((0 : ZMod Lx), j)) ((Finset.Ico 1 Lx).image
      (fun k : ℕ ↦ (Sum.inl ((k : ZMod Lx), j) : CylSite Lx))) =
      Finset.univ.image (fun i : ZMod Lx ↦ Sum.inl (i, j)) := by
  ext s; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Ico, Finset.mem_univ,
    true_and]; constructor
  · rintro (rfl | ⟨k, _, rfl⟩); exacts [⟨0, rfl⟩, ⟨(k : ZMod Lx), rfl⟩]
  · rintro ⟨i, rfl⟩; by_cases hi : i = 0; · subst hi; exact Or.inl rfl
    · right; exact ⟨i.val, ⟨Nat.pos_of_ne_zero (fun h ↦ hi ((ZMod.val_eq_zero i).mp h)),
        ZMod.val_lt i⟩, by rw [ZMod.natCast_zmod_val]⟩

/-- Stage 5 stabilization (`H^{D_R, 0; D_R, 1/2}_c[g⁻¹]`): action of
`cylULxMinusOneZero N * cylUZeroBarZero N * cylUBulk N * cylUStart N` equals `cylUStart N`
applied to the dual observables. -/
lemma conjStarAlgAut_cylUClose_cylExtPlaquette (hLx : 3 ≤ Lx) {N : ℕ} (i : ZMod Lx) {j : ℤ}
    (hj : j.natAbs + 3 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylULxMinusOneZero N * (cylUZeroBarZero N * (cylUBulk N * cylUStart N)))
      (cylExtPlaquette (i, j)) =
      Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N) (cylX (i, j)) := by
  have hfg : ∀ a b, cylCol (Lx := Lx) 0 a ≠ Sum.inr (b - 1) := fun a b ↦ cylCol_ne_anc 0 a (b - 1)
  rw [lpConj_mul, conjStarAlgAut_cylUZeroBarZero_bulk_cylExtPlaquette hLx i hj]
  by_cases hi0 : i = 0
  · subst hi0; simp only [↓reduceIte]
    rw [conjStarAlgAut_cylUStart_cylX_of_ne_one hLx (cyl_zero_ne_one hLx) j, cylULxMinusOneZero]
    have hset : ({Sum.inr j, Sum.inr (j - 1), Sum.inl (0, j), Sum.inl (0, j + 1)} :
        Finset (CylSite Lx)) = {Sum.inl (0, j), Sum.inl (0, j + 1)} ∪
        {Sum.inr j, Sum.inr (j - 1)} := by ext s; simp; tauto
    have hz := conjStarAlgAut_lpShiftMove_zPair (N := N) (cylCol 0) (fun y ↦ Sum.inr (y - 1))
      (cylCol_inj 0) hfg (j := j) (by omega) (sx := ∅) (sz := {Sum.inr j, Sum.inr (j - 1)})
      (by simp) (by simp) (cylAncPair_not_col 0 j (j - 1))
    conv_rhs at hz => rw [add_sub_cancel_right, Finset.pair_comm (Sum.inr (j - 1)) _,
      symmDiff_self, Finset.bot_eq_empty, lpPauliZProdOp_empty, mul_one, insert_empty_eq,
      lpPauliXProdOp_singleton, ← cylX_def]
    conv_lhs => arg 2; rw [hset, ← one_mul (lpPauliZProdOp _), ← lpPauliXProdOp_empty]
    exact hz
  · simp only [hi0, ↓reduceIte]; by_cases hi1 : i = 1
    · subst hi1; simp only [↓reduceIte]
      rw [conjStarAlgAut_cylUStart_cylX_one hLx (by omega), cylULxMinusOneZero,
        mul_assoc, cylAncZ_pair_eq]
      exact conj_shift_cylX_mul_z_disjoint (cylCol 0) (fun y ↦ Sum.inr (y - 1)) (cylCol_inj 0) hfg
        (cylCol_ne hi0 j) (fun _ ↦ cylCol_ne_anc _ _ _) (cylAncPair_not_col 0 j (j - 1))
    · simp only [hi1, ↓reduceIte]
      rw [conjStarAlgAut_cylUStart_cylX_of_ne_one hLx hi1 j, cylULxMinusOneZero]
      exact conj_shift_cylX_disjoint (cylCol 0) (fun y ↦ Sum.inr (y - 1)) (cylCol_inj 0) hfg
        (cylCol_ne hi0 j) (fun _ ↦ cylCol_ne_anc _ _ _)

lemma conjStarAlgAut_cylUClose_cylX (hLx : 3 ≤ Lx) {N : ℕ} (i : ZMod Lx) {j : ℤ}
    (hj : j.natAbs + 3 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylULxMinusOneZero N * (cylUZeroBarZero N * (cylUBulk N * cylUStart N))) (cylX (i, j)) =
      Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N)
        (cylExtPlaquette (i - 1, j - 1)) := by
  have hfg : ∀ a b, cylCol (Lx := Lx) 0 a ≠ Sum.inr (b - 1) := fun a b ↦ cylCol_ne_anc 0 a (b - 1)
  have hg : Function.Injective (fun y ↦ (Sum.inr (y - 1) : CylSite Lx)) :=
    fun _ _ h ↦ by have := Sum.inr.inj h; omega
  rw [lpConj_mul, conjStarAlgAut_cylUZeroBarZero_bulk_cylX hLx i hj]
  by_cases hi1 : i = 1
  · subst hi1; simp only [↓reduceIte, sub_self]
    rw [conjStarAlgAut_cylUStart_cylExtPlaquette_zero hLx (by omega), sub_add_cancel,
      cylULxMinusOneZero]
    conv_lhs => arg 2; rw [cylAncX_def, ← lpPauliXProdOp_singleton, ← mul_one (lpPauliXProdOp _),
      ← lpPauliZProdOp_empty, ← insert_empty_eq (Sum.inr (j - 1))]
    rw [conjStarAlgAut_lpShiftMove_targetX (cylCol 0) (fun y ↦ Sum.inr (y - 1)) (cylCol_inj 0) hg
      hfg (by omega) (by simp) (by simp) (by simp), lpEmpty_symmDiff, insert_empty_eq,
      lpPauliXProdOp_singleton, ← cylAncX_def]
    conv_rhs => rw [mul_assoc]; arg 2; rw [show cylZ (0, j) = cylZ (0, j - 1 + 1) by ring_nf,
      cylZ_pair_eq, show (j - 1 + 1 : ℤ) = j by ring]
    congr 2; ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; exact or_comm
  · have him1 : i - 1 ≠ 0 := fun h ↦ hi1 (by linear_combination h)
    rw [conjStarAlgAut_cylUStart_cylExtPlaquette_of_ne_zero hLx him1 (j - 1)]
    simp only [hi1, ↓reduceIte]; by_cases hi0 : i = 0
    · subst hi0; simp only [↓reduceIte]; rw [cylULxMinusOneZero]
      have h0m1 : (-1 : ZMod Lx) ≠ 0 := fun h ↦ cyl_zero_ne_one hLx (by linear_combination h)
      conv_lhs => arg 2; arg 1; rw [cylX_def, ← lpPauliXProdOp_singleton,
        ← insert_empty_eq (Sum.inl ((0 : ZMod Lx), j))]
      rw [conjStarAlgAut_lpShiftMove_x (cylCol 0) (fun y ↦ Sum.inr (y - 1)) (cylCol_inj 0) hfg
        (by omega) (by simp) (by simp) (cylPair_not_col h0m1 j (j - 1)), lpPauliXProdOp_empty,
        one_mul, show (-1 : ZMod Lx) = 0 - 1 from by ring, cyl_pair_eq_barePlaquette hLx 0 j]
    · simp only [hi0, ↓reduceIte]
      exact conj_shift_cylBare_disjoint (cylCol 0) (fun y ↦ Sum.inr (y - 1)) (cylCol_inj 0) hfg
        (cylPlaqSupport_not_col (i - 1, j - 1) him1.symm
          (by simpa [sub_add_cancel] using Ne.symm hi0))

lemma conjStarAlgAut_cylUClose_cylAncZ [NeZero Lx] (hLx : 3 ≤ Lx) {N : ℕ} {j : ℤ}
    (hj : j.natAbs + 3 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (cylULxMinusOneZero N * (cylUZeroBarZero N * (cylUBulk N * cylUStart N))) (cylAncZ j) =
      Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N)
        (lpPauliXProdOp (Finset.univ.image (fun i : ZMod Lx ↦ Sum.inl (i, j)))) := by
  have hfg : ∀ a b, cylCol (Lx := Lx) 0 a ≠ Sum.inr (b - 1) := fun a b ↦ cylCol_ne_anc 0 a (b - 1)
  rw [lpConj_mul, conjStarAlgAut_cylUZeroBarZero_bulk_cylAncZ hLx hj, cylULxMinusOneZero]
  have hsx1 : ∀ q ∈ (Finset.Ico 1 Lx).image
      (fun k : ℕ ↦ (Sum.inl ((k : ZMod Lx), j) : CylSite Lx)), ∀ a, q ≠ Sum.inl (0, a) := by
    intro q hq a h; rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩; rw [Finset.mem_Ico] at ht
    exact cyl_natCast_ne ht.2 (NeZero.pos Lx) (by omega)
      (by simpa using (Prod.mk.inj (Sum.inl.inj h)).1)
  have hsx2 : ∀ q ∈ (Finset.Ico 1 Lx).image
      (fun k : ℕ ↦ (Sum.inl ((k : ZMod Lx), j) : CylSite Lx)), ∀ a, q ≠ Sum.inr (a - 1) :=
    fun q hq a h ↦ by rcases Finset.mem_image.mp hq with ⟨_, _, rfl⟩; exact cylCol_ne_anc _ _ _ h
  have hL := conjStarAlgAut_lpShiftMove_zPair (N := N) (cylCol 0) (fun y ↦ Sum.inr (y - 1))
    (cylCol_inj 0) hfg (j := j) (by omega) (sz := ∅) hsx1 hsx2 (by simp)
  rw [Finset.union_empty, lpEmpty_symmDiff, cyl_zmod_zero_insert_ico] at hL
  rw [hL, cylUStart_eq (cyl_zero_ne_one hLx)]
  have hjW : j ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  have hjmW : j - 1 ∈ lpWindow N := mem_lpWindow.mpr ⟨by omega, by omega⟩
  have hU : Finset.univ.image (fun i : ZMod Lx ↦ (Sum.inl (i, j) : CylSite Lx)) =
      insert (Sum.inl ((1 : ZMod Lx), j))
        ((Finset.univ.erase (1 : ZMod Lx)).image (fun i : ZMod Lx ↦ Sum.inl (i, j))) := by
    ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, ne_eq]; constructor
    · rintro ⟨i, rfl⟩; by_cases hi : i = 1; · exact Or.inl (hi ▸ rfl)
      · exact Or.inr ⟨i, ⟨hi, trivial⟩, rfl⟩
    · rintro (rfl | ⟨i, _, rfl⟩); exacts [⟨1, rfl⟩, ⟨i, rfl⟩]
  have hR := conjStarAlgAut_lpCzHadamard_targetX (N := N) Sum.inr (cylCol 1) (cylCol_inj 1)
    (cylAnc_ne_col 1) hjW hjmW
    (sx := (Finset.univ.erase (1 : ZMod Lx)).image (fun i : ZMod Lx ↦ Sum.inl (i, j))) (sz := ∅)
    (fun q hq _ ↦ by rcases Finset.mem_image.mp hq with ⟨_, _, rfl⟩; exact cylCol_ne_anc _ _ _)
    (fun q hq _ ↦ by
      rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
      exact cylCol_ne (Finset.mem_erase.mp hi).1 _ _)
    (by simp)
  rw [← hU, lpEmpty_symmDiff] at hR
  conv_rhs => arg 2; rw [← mul_one (lpPauliXProdOp _), ← lpPauliZProdOp_empty]
  rw [hR]; congr 2; ext s; simp only [add_sub_cancel_right, Finset.mem_insert, Finset.mem_singleton]
  exact or_comm

private lemma cylU_eq_star_start_mul_close (N : ℕ) :
    (cylU (Lx := Lx) N : unitary (cylSpace Lx →L[ℂ] cylSpace Lx)) =
      star (cylUStart N) *
        (cylULxMinusOneZero N * (cylUZeroBarZero N * (cylUBulk N * cylUStart N))) := by
  rw [cylU, cylUFinish]; simp only [mul_assoc]

/-- Main cylinder bond-algebraic automorphism (`eqn:xm_automorphism_cyl`, L2089–2096) on
`cylExtPlaquette (i, j)`. -/
theorem conjStarAlgAut_cylU_cylExtPlaquette (hLx : 3 ≤ Lx) {N : ℕ} (i : ZMod Lx) {j : ℤ}
    (hj : j.natAbs + 3 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylU N) (cylExtPlaquette (i, j)) =
      cylX (i, j) := by
  rw [cylU_eq_star_start_mul_close, lpConj_mul, conjStarAlgAut_cylUClose_cylExtPlaquette hLx i hj,
    lpConj_star]

/-- Main cylinder bond-algebraic automorphism (`eqn:xm_automorphism_cyl`) on `cylX (i, j)`. -/
theorem conjStarAlgAut_cylU_cylX (hLx : 3 ≤ Lx) {N : ℕ} (i : ZMod Lx) {j : ℤ}
    (hj : j.natAbs + 3 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylU N) (cylX (i, j)) =
      cylExtPlaquette (i - 1, j - 1) := by
  rw [cylU_eq_star_start_mul_close, lpConj_mul, conjStarAlgAut_cylUClose_cylX hLx i hj, lpConj_star]

/-- Bulk-column case (`i ≠ 1`) of `conjStarAlgAut_cylU_cylX`. -/
theorem conjStarAlgAut_cylU_cylX_of_ne_one (hLx : 3 ≤ Lx) {N : ℕ} {i : ZMod Lx} (hi : i ≠ 1)
    {j : ℤ} (hj : j.natAbs + 3 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylU N) (cylX (i, j)) =
      cylBarePlaquette (i - 1, j - 1) := by
  rw [conjStarAlgAut_cylU_cylX hLx i hj, cylExtPlaquette_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd (by linear_combination h : i = 1) hi)]

/-- Defect-column case (`i = 1`) of `conjStarAlgAut_cylU_cylX`. -/
theorem conjStarAlgAut_cylU_cylX_one (hLx : 3 ≤ Lx) {N : ℕ} {j : ℤ} (hj : j.natAbs + 3 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylU N) (cylX (1, j)) =
      cylExtPlaquette (0, j - 1) := by
  rw [conjStarAlgAut_cylU_cylX hLx 1 hj, sub_self]

/-- Ancilla $Z$ generator maps to the horizontal non-invertible $X$-symmetry loop (`L2096`). -/
theorem conjStarAlgAut_cylU_cylAncZ [NeZero Lx] (hLx : 3 ≤ Lx) {N : ℕ} {j : ℤ}
    (hj : j.natAbs + 3 ≤ N) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylU N) (cylAncZ j) =
      lpPauliXProdOp (Finset.univ.image (fun i : ZMod Lx ↦ Sum.inl (i, j))) := by
  rw [cylU_eq_star_start_mul_close, lpConj_mul, conjStarAlgAut_cylUClose_cylAncZ hLx hj,
    lpConj_star]

/-- Finite-window Xu–Moore duality (`eqn:xu_moore_duality_on_cyl`, L1354, L2160) on `[-R, R]`. -/
theorem conjStarAlgAut_cylU_cylLocalHam [NeZero Lx] (hLx : 3 ≤ Lx) {N R : ℕ} (hRN : R + 3 ≤ N)
    (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylU N) (cylLocalHam R g) =
      ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
        ((g⁻¹ : ℂ) • cylX (i, j) + (g : ℂ) • cylExtPlaquette (i - 1, j - 1)) := by
  rw [cylLocalHam, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [mem_lpWindow] at hj
  rw [map_add, map_smul, map_smul, conjStarAlgAut_cylU_cylExtPlaquette hLx i (by omega),
    conjStarAlgAut_cylU_cylX hLx i (by omega)]

/-- Shifted-window form of `conjStarAlgAut_cylU_cylLocalHam` showing equality with
`cylLocalHam R g⁻¹` up to the vertical window boundary terms at `-(R : ℤ) - 1` and `(R : ℤ)`. -/
theorem conjStarAlgAut_cylU_cylLocalHam_shifted [NeZero Lx] (hLx : 3 ≤ Lx) {N R : ℕ}
    (hRN : R + 4 ≤ N) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylU N) (cylLocalHam R g) =
      cylLocalHam R g⁻¹ + (g : ℂ) • ∑ i : ZMod Lx,
        (cylExtPlaquette (i, -(R : ℤ) - 1) - cylExtPlaquette (i, (R : ℤ))) := by
  rw [conjStarAlgAut_cylU_cylLocalHam hLx (by omega) g]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, cylLocalHam, Complex.ofReal_inv, inv_inv]
  have heq : (∑ i : ZMod Lx, ∑ j ∈ lpWindow R, cylExtPlaquette (i - 1, j - 1)) =
      (∑ i : ZMod Lx, ∑ j ∈ lpWindow R, cylExtPlaquette (i, j)) +
        ∑ i : ZMod Lx, (cylExtPlaquette (i, -(R : ℤ) - 1) - cylExtPlaquette (i, (R : ℤ))) := by
    rw [← Finset.sum_add_distrib, Fintype.sum_equiv (Equiv.subRight (1 : ZMod Lx))
      (fun i ↦ ∑ j ∈ lpWindow R, cylExtPlaquette (i - 1, j - 1))
      (fun i ↦ ∑ j ∈ lpWindow R, cylExtPlaquette (i, j - 1)) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : lpWindow R = insert (R : ℤ) (Finset.Icc (-(R : ℤ)) ((R : ℤ) - 1)) := by
      ext y; simp only [mem_lpWindow, Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : Finset.Icc (-(R : ℤ) - 1) ((R : ℤ) - 1) =
        insert (-(R : ℤ) - 1) (Finset.Icc (-(R : ℤ)) ((R : ℤ) - 1)) := by
      ext y; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hbij : ∑ j ∈ lpWindow R, cylExtPlaquette (i, j - 1) =
        ∑ y ∈ Finset.Icc (-(R : ℤ) - 1) ((R : ℤ) - 1), cylExtPlaquette (i, y) :=
      Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ by rw [mem_lpWindow] at hj; simp; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun y hy ↦ ⟨y + 1, by simp only [Finset.mem_Icc] at hy; rw [mem_lpWindow]; omega, by ring⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, h2, h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; abel
  rw [heq, smul_add]; abel

end CylinderStabilizationAndDuality

end Papers.arxiv_2512_21436
