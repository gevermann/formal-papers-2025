module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09661.KasteleynSignFormula

/-!
# Unconditional Free, Cylindrical, and Toroidal Dimer Partition-Function Theorems and Theorems D–E

Formalization of the free, cylindrical, and toroidal 4-Pfaffian dimer partition-function identities
and the lattice Kasteleyn Theorems D and E from Sections 3.2 and 3.4 of "Ising 100: review of
solutions" (`arXiv:2504.09661v1`), built on `Papers.«arxiv-2504.09661».KasteleynSignFormula`.

## Main declarations
- `freeDimerPartition_eq_pfaffian`: `Pf(A_F) = hafnian W_F` (Section 3.2, eq. 1005).
- `vertCylDimerPartition_eq_pfaffian`: `Pf(A_VC) = hafnian W_VC` for odd `N` (Section 3.4, L1544).
- `cylDimerPartition_eq_pfaffian`: `Pf(A_C) = hafnian W_C` under choice 2 (Section 3.4, eq. 1633).
- `toroidal_matching_sign`: `termSign S M = arfSign s₁ s₂ (vertWrapParity M) (horizWrapParity M)`
  for all spin structures `s₁, s₂ ∈ {±1}` (Table L1778–1793).
- `toroidalDimer_eq_four_pfaffians`, `toroidalDimer_eq_half_four_pfaffians`: unconditional
  4-Pfaffian Arf formula `2 * Z^(t)_{2m, N} = -Pf(A₁) + Pf(A₂) + Pf(A₃) + Pf(A₄)` (eqs. 1739, 1798).
- `IsLatticeEdge`, `gauge_eq_of_planar_squares`, `gauge_eq_of_cyl_squares`,
  `cycleOrientationParity_gauge_inv`, `cycleOrientationParity_standard_eq_neg_one`: vertex-gauge
  equivalence of clockwise-odd lattice orientations and transition-cycle parity.
- `kasteleyn_theorem_D`, `kasteleyn_theorem_D_pfaffian`: planar Kasteleyn Theorem D (Section 3.2,
  L1190) and its Pfaffian corollary.
- `kasteleyn_theorem_E`, `kasteleyn_theorem_E_pfaffian`, `kasteleyn_theorem_E_nonvacuous`:
  cylindrical Kasteleyn Theorem E (Section 3.4, L1647), its Pfaffian corollary, and joint
  non-vacuity on `latticeSignMatrix m N true false (-1) 0`.
-/

public section

namespace Papers.arxiv_2504_09661

open scoped Matrix
open TauCeti Equiv

private lemma matchingWeight_latticeWeightMatrix_eq_zero_of_not_lattice {R : Type*} [CommRing R]
    {m N : ℕ} {hw vw : Bool} {z₁ z₂ : R} {M : PerfectMatching (Fin (2 * (m * N)))}
    (hnot : ¬IsLatticeMatching hw vw M) :
    matchingWeight (latticeWeightMatrix m N hw vw z₁ z₂) M = 0 := by
  have ⟨u, hu⟩ : ∃ u : Fin (2 * (m * N)),
      ¬((((evenGridEquiv m N).symm u).2 = ((evenGridEquiv m N).symm (M.val u)).2 ∧
          lineSign (2 * m) hw 1 ((evenGridEquiv m N).symm u).1
            ((evenGridEquiv m N).symm (M.val u)).1 ≠ 0) ∨
        (((evenGridEquiv m N).symm u).1 = ((evenGridEquiv m N).symm (M.val u)).1 ∧
          lineSign N vw 1 ((evenGridEquiv m N).symm u).2
            ((evenGridEquiv m N).symm (M.val u)).2 ≠ 0)) := by
    by_contra hall; apply hnot; rw [isLatticeMatching_iff]; intro u
    by_contra hnu; exact hall ⟨u, hnu⟩
  have h1 : ¬(((evenGridEquiv m N).symm u).2 = ((evenGridEquiv m N).symm (M.val u)).2 ∧
      lineSign (2 * m) hw 1 ((evenGridEquiv m N).symm u).1
        ((evenGridEquiv m N).symm (M.val u)).1 ≠ 0) := fun h ↦ hu (Or.inl h)
  have h2 : ¬(((evenGridEquiv m N).symm u).1 = ((evenGridEquiv m N).symm (M.val u)).1 ∧
      lineSign N vw 1 ((evenGridEquiv m N).symm u).2
        ((evenGridEquiv m N).symm (M.val u)).2 ≠ 0) := fun h ↦ hu (Or.inr h)
  have hzero : ∀ v : Fin (2 * (m * N)), (v = u ∨ v = M.val u) →
      latticeWeightMatrix m N hw vw z₁ z₂ v (M.val v) = 0 := by
    intro v hv; rcases hv with rfl | rfl
    · rw [latticeWeightMatrix_apply]; simp [h1, h2]
    · have hW := congrFun (congrFun (latticeWeightMatrix_transpose (R := R) m N hw vw z₁ z₂)
        u) (M.val u)
      simp only [Matrix.transpose_apply] at hW
      rw [M.apply_apply, hW, latticeWeightMatrix_apply]; simp [h1, h2]
  rw [matchingWeight_def]
  rcases lt_or_gt_of_ne (Ne.symm (M.apply_ne u)) with hlt | hgt
  · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      (hzero u (Or.inl rfl))
  · have hlt' : M.val u < M.val (M.val u) := by rwa [M.apply_apply]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
      (hzero (M.val u) (Or.inr rfl))

/-- **Free-BC dimer partition function (Section 3.2, eq. 1005)**: on `G(2m, N)` with free boundary
conditions, `Pf(A_F) = hafnian W_F` unconditionally for all `m, N : ℕ` and any commutative ring. -/
theorem freeDimerPartition_eq_pfaffian {R : Type*} [CommRing R] (m N : ℕ) (z₁ z₂ : R) :
    (isAlternating_latticeKasteleynMatrix m N false false z₁ z₂ 0 0).pfaffian =
      hafnian (latticeWeightMatrix m N false false z₁ z₂) := by
  rw [pfaffian_eq_sum_perfectMatching, hafnian_def]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hM : IsLatticeMatching false false M
  · rw [latticeKasteleynMatrix_def, matchingWeight_sign_mul, ← mul_assoc, ← Int.cast_mul,
      ← termSign_def, lattice_termSign_eq 0 0 hM, horizWrapCount_eq_zero_of_false hM,
      vertWrapCount_eq_zero_of_false hM]
    simp
  · rw [latticeKasteleynMatrix_def, matchingWeight_sign_mul,
      matchingWeight_latticeWeightMatrix_eq_zero_of_not_lattice hM, mul_zero, mul_zero]

/-- **Vertical-cylinder dimer partition function for odd `N` (Section 3.4, L1544)**: when `N` is
odd, vertical wrap sign `+1` aligns all matching signs, so `Pf(A_VC) = hafnian W_VC`. -/
theorem vertCylDimerPartition_eq_pfaffian {R : Type*} [CommRing R] {m N : ℕ} (hN : Odd N)
    (z₁ z₂ : R) :
    (isAlternating_latticeKasteleynMatrix m N false true z₁ z₂ 0 1).pfaffian =
      hafnian (latticeWeightMatrix m N false true z₁ z₂) := by
  rw [pfaffian_eq_sum_perfectMatching, hafnian_def]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hM : IsLatticeMatching false true M
  · obtain ⟨k, hk⟩ := even_vertWrapCount_of_odd hN hM
    rw [latticeKasteleynMatrix_def, matchingWeight_sign_mul, ← mul_assoc, ← Int.cast_mul,
      ← termSign_def, lattice_termSign_eq 0 1 hM, horizWrapCount_eq_zero_of_false hM, hk]
    simp [← two_mul, pow_mul]
  · rw [latticeKasteleynMatrix_def, matchingWeight_sign_mul,
      matchingWeight_latticeWeightMatrix_eq_zero_of_not_lattice hM, mul_zero, mul_zero]

/-- **Horizontal-cylinder dimer partition function (Section 3.4, eq. 1633)**: choice 2 (`s₁ = -1`)
yields `Pf(A_C) = hafnian W_C` unconditionally for all `m, N : ℕ` and any commutative ring. -/
theorem cylDimerPartition_eq_pfaffian {R : Type*} [CommRing R] (m N : ℕ) (z₁ z₂ : R) :
    (isAlternating_latticeKasteleynMatrix m N true false z₁ z₂ (-1) 0).pfaffian =
      hafnian (latticeWeightMatrix m N true false z₁ z₂) := by
  rw [pfaffian_eq_sum_perfectMatching, hafnian_def]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hM : IsLatticeMatching true false M
  · rw [latticeKasteleynMatrix_def, matchingWeight_sign_mul, ← mul_assoc, ← Int.cast_mul,
      ← termSign_def, lattice_termSign_eq (-1) 0 hM, vertWrapCount_eq_zero_of_false hM]
    simp [← mul_pow]
  · rw [latticeKasteleynMatrix_def, matchingWeight_sign_mul,
      matchingWeight_latticeWeightMatrix_eq_zero_of_not_lattice hM, mul_zero, mul_zero]

private lemma pow_eq_ite_zmod2 {s : ℤ} (hs : s ^ 2 = 1) (k : ℕ) :
    s ^ k = if (k : ZMod 2) = 0 then 1 else s := by
  have hmod : s ^ k = s ^ (k % 2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2]
    rw [pow_add, pow_mul, hs, one_pow, one_mul]
  have hcast : (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod k 2]
    push_cast; simp [show (2 : ZMod 2) = 0 by decide]
  rw [hmod, hcast]
  have hk2 := Nat.mod_lt k (by omega : 0 < 2)
  interval_cases (k % 2) <;> simp

/-- **Toroidal matching sign theorem (Table L1778–1793)**: for any toroidal spin structure
`s₁, s₂ ∈ {±1}`, every toroidal lattice matching `M` has Pfaffian term sign equal to
`arfSign s₁ s₂ (vertWrapParity M) (horizWrapParity M)`. -/
theorem toroidal_matching_sign {m N : ℕ} {s₁ s₂ : ℤ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching true true M) :
    termSign (latticeSignMatrix m N true true s₁ s₂) M =
      arfSign s₁ s₂ (vertWrapParity M) (horizWrapParity M) := by
  rw [lattice_termSign_eq s₁ s₂ hM, arfSign_def, horizWrapParity_def, vertWrapParity_def,
    pow_eq_ite_zmod2 hs₁, pow_eq_ite_zmod2 hs₂]
  congr 2; apply neg_one_pow_eq_of_zmod2
  push_cast; simp

/-- **Toroidal 4-Pfaffian Arf theorem (Section 3.4, eqs. 1739, 1798)**: over any commutative ring
`R`, `2 * Z^(t)_{2m, N} = -Pf(A₁) + Pf(A₂) + Pf(A₃) + Pf(A₄)` unconditionally for all `m, N : ℕ`. -/
theorem toroidalDimer_eq_four_pfaffians {R : Type*} [CommRing R] (m N : ℕ) (z₁ z₂ : R) :
    2 * hafnian (latticeWeightMatrix m N true true z₁ z₂) =
      -(isAlternating_latticeKasteleynMatrix m N true true z₁ z₂ 1 1).pfaffian +
        (isAlternating_latticeKasteleynMatrix m N true true z₁ z₂ 1 (-1)).pfaffian +
        (isAlternating_latticeKasteleynMatrix m N true true z₁ z₂ (-1) 1).pfaffian +
        (isAlternating_latticeKasteleynMatrix m N true true z₁ z₂ (-1) (-1)).pfaffian := by
  simp only [pfaffian_eq_sum_perfectMatching, hafnian_def, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases hM : IsLatticeMatching true true M
  · simp only [latticeKasteleynMatrix_def, matchingWeight_sign_mul, ← mul_assoc, ← Int.cast_mul,
      ← termSign_def]
    rw [toroidal_matching_sign (by norm_num) (by norm_num) hM,
      toroidal_matching_sign (by norm_num) (by norm_num) hM,
      toroidal_matching_sign (by norm_num) (by norm_num) hM,
      toroidal_matching_sign (by norm_num) (by norm_num) hM]
    have harf := congrArg (Int.cast (R := R))
      (arf_four_sign_sum (vertWrapParity M) (horizWrapParity M))
    push_cast at harf
    linear_combination -harf * matchingWeight (latticeWeightMatrix m N true true z₁ z₂) M
  · simp only [latticeKasteleynMatrix_def, matchingWeight_sign_mul,
      matchingWeight_latticeWeightMatrix_eq_zero_of_not_lattice hM, mul_zero, neg_zero, add_zero]

/-- **Toroidal 4-Pfaffian formula over characteristic-zero fields (eq. 1798)**:
`Z^(t)_{2m, N} = (1 / 2) * (-Pf(A₁) + Pf(A₂) + Pf(A₃) + Pf(A₄))`. -/
theorem toroidalDimer_eq_half_four_pfaffians {K : Type*} [Field K] [CharZero K]
    (m N : ℕ) (z₁ z₂ : K) :
    hafnian (latticeWeightMatrix m N true true z₁ z₂) =
      (1 / 2 : K) *
        (-(isAlternating_latticeKasteleynMatrix m N true true z₁ z₂ 1 1).pfaffian +
          (isAlternating_latticeKasteleynMatrix m N true true z₁ z₂ 1 (-1)).pfaffian +
          (isAlternating_latticeKasteleynMatrix m N true true z₁ z₂ (-1) 1).pfaffian +
          (isAlternating_latticeKasteleynMatrix m N true true z₁ z₂ (-1) (-1)).pfaffian) := by
  rw [← toroidalDimer_eq_four_pfaffians]; field_simp

/-! ### Lattice Adjacency, Vertex-Gauge Equivalence, and Kasteleyn Theorems D and E -/

/-- Nearest-neighbor adjacency predicate on the `(hw, vw)` lattice `G(2m, N)`. -/
def IsLatticeEdge {m N : ℕ} (hw vw : Bool) (u v : Fin (2 * (m * N))) : Prop :=
  let pu := (evenGridEquiv m N).symm u
  let pv := (evenGridEquiv m N).symm v
  (pu.2 = pv.2 ∧ lineSign (2 * m) hw 1 pu.1 pv.1 ≠ 0) ∨
  (pu.1 = pv.1 ∧ lineSign N vw 1 pu.2 pv.2 ≠ 0)

/-- Definitional characterization of `IsLatticeEdge`. -/
theorem isLatticeEdge_iff {m N : ℕ} (hw vw : Bool) (u v : Fin (2 * (m * N))) :
    IsLatticeEdge hw vw u v ↔
      let pu := (evenGridEquiv m N).symm u
      let pv := (evenGridEquiv m N).symm v
      (pu.2 = pv.2 ∧ lineSign (2 * m) hw 1 pu.1 pv.1 ≠ 0) ∨
      (pu.1 = pv.1 ∧ lineSign N vw 1 pu.2 pv.2 ≠ 0) := by
  exact Iff.rfl

private lemma isLatticeEdge_of_horiz_succ {m N : ℕ} {i : ℕ} (hi : i + 1 < 2 * m) (j : Fin N)
    (hw : Bool) :
    IsLatticeEdge hw false (evenGridEquiv m N (⟨i, by omega⟩, j))
      (evenGridEquiv m N (⟨i + 1, hi⟩, j)) := by
  rw [isLatticeEdge_iff]; left; simp [lineSign_def]

private lemma isLatticeEdge_of_vert_succ {m N : ℕ} (i : Fin (2 * m)) {j : ℕ} (hj : j + 1 < N)
    (hw : Bool) :
    IsLatticeEdge hw false (evenGridEquiv m N (i, ⟨j, by omega⟩))
      (evenGridEquiv m N (i, ⟨j + 1, hj⟩)) := by
  rw [isLatticeEdge_iff]; right; simp [lineSign_def]

private lemma latticeSignMatrix_sq_eq_one_of_isLatticeEdge {m N : ℕ} {hw : Bool}
    {u v : Fin (2 * (m * N))} (he : IsLatticeEdge hw false u v) :
    (latticeSignMatrix m N hw false (if hw then -1 else 0) 0 u v) ^ 2 = 1 := by
  rw [latticeSignMatrix_apply, latticeKasteleynSign_def]
  rcases (isLatticeEdge_iff hw false u v).mp he with ⟨h2, hl⟩ | ⟨h1, hl⟩
  · simp only [h2, ↓reduceIte]
    rw [lineSign_def] at hl ⊢
    cases hw
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      split_ifs at hl ⊢ <;> first | exact absurd rfl hl | norm_num
    · simp only [Bool.true_and, ↓reduceIte] at hl ⊢
      split_ifs at hl ⊢ <;> first | exact absurd rfl hl | norm_num
  · have h2ne : ((evenGridEquiv m N).symm u).2 ≠ ((evenGridEquiv m N).symm v).2 := by
      intro heq; rw [heq, lineSign_def] at hl
      simp only [Nat.add_eq_left, one_ne_zero, ↓reduceIte, Bool.false_and,
        Bool.false_eq_true] at hl
      exact hl rfl
    simp only [h2ne, h1, ↓reduceIte, mul_pow]
    have hpow : ∀ k : ℕ, ((-1 : ℤ) ^ k) ^ 2 = 1 := fun k ↦ by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow, one_mul]
    rw [lineSign_def] at hl ⊢
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hl ⊢
    split_ifs at hl ⊢ <;> first | exact absurd rfl hl | norm_num

private lemma unit_mul_solve {a b x : ℤ} (ha : a ^ 2 = 1) (h : b = a * x) : x = a * b := by
  linear_combination -a * h - x * ha

private lemma unit_square_solve {a b c d x : ℤ}
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (hd : d ^ 2 = 1)
    (h : a * b * x * (c * d) * (a * c) = 1) : x = b * d := by
  have h1 := congrArg (b * d * ·) h
  have h2 : b * d * (a * b * x * (c * d) * (a * c)) =
      a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 * x := by ring
  rw [h2, ha, hb, hc, hd] at h1
  simpa only [one_mul, mul_one] using h1

private lemma unit_wrap_square_solve {a b c d x : ℤ}
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (hd : d ^ 2 = 1)
    (h : a * b * (b * c) * x * (a * d) = 1) : x = d * c := by
  have h1 := congrArg (d * c * ·) h
  have h2 : d * c * (a * b * (b * c) * x * (a * d)) =
      a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 * x := by ring
  rw [h2, ha, hb, hc, hd] at h1
  simpa only [one_mul, mul_one] using h1

private lemma isLatticeEdge_cases {m N : ℕ} {hw : Bool} {u v : Fin (2 * (m * N))}
    (he : IsLatticeEdge hw false u v) :
    let pu := (evenGridEquiv m N).symm u
    let pv := (evenGridEquiv m N).symm v
    (pu.2 = pv.2 ∧ (pu.1.val + 1 = pv.1.val ∨ pv.1.val + 1 = pu.1.val ∨
      (hw = true ∧ 3 ≤ 2 * m ∧ ((pu.1.val + 1 = 2 * m ∧ pv.1.val = 0) ∨
        (pv.1.val + 1 = 2 * m ∧ pu.1.val = 0))))) ∨
    (pu.1 = pv.1 ∧ (pu.2.val + 1 = pv.2.val ∨ pv.2.val + 1 = pu.2.val)) := by
  rcases (isLatticeEdge_iff hw false u v).mp he with ⟨h2, hl⟩ | ⟨h1, hl⟩
  · left; refine ⟨h2, ?_⟩; rw [lineSign_def] at hl; split_ifs at hl <;> simp_all
  · right; refine ⟨h1, ?_⟩; rw [lineSign_def] at hl; split_ifs at hl <;> simp_all

private lemma gauge_eq_of_squares_aux {m N : ℕ} (hm : 0 < m) (hN : 0 < N) (hw : Bool)
    {S : Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) ℤ} (hS : S.IsAlternating)
    (hunit : ∀ u v : Fin (2 * (m * N)), IsLatticeEdge hw false u v → S u v ^ 2 = 1)
    (hsq : ∀ (i : Fin (2 * m - 1)) (j : Fin (N - 1)),
      cycleOrientationParity (fun a b ↦ S a b)
        (evenGridEquiv m N ∘ elemSquareCycle i j) = -1)
    (hwrap : hw = true → ∃ (hm2 : 2 ≤ m),
      cycleOrientationParity (fun a b ↦ S a b)
        (evenGridEquiv m N ∘ elemClass2Cycle ⟨0, hN⟩) = -1 ∧
      ∀ (j : Fin N) (hj : j.val + 1 < N),
        cycleOrientationParity (fun a b ↦ S a b)
          (evenGridEquiv m N ∘ elemWrapSquareCycle (by omega) j hj) = -1) :
    ∃ g : Fin (2 * (m * N)) → ℤ,
      (∀ u : Fin (2 * (m * N)), g u ^ 2 = 1) ∧
      ∀ u v : Fin (2 * (m * N)), IsLatticeEdge hw false u v →
        S u v = g u * g v * latticeSignMatrix m N hw false (if hw then -1 else 0) 0 u v := by
  let s₁ : ℤ := if hw then -1 else 0
  let S₀ : Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) ℤ :=
    latticeSignMatrix m N hw false s₁ 0
  have hS₀ : S₀.IsAlternating := isAlternating_latticeSignMatrix m N hw false s₁ 0
  let e := evenGridEquiv m N
  let r : Fin (2 * m) × Fin N → Fin (2 * m) × Fin N → ℤ :=
    fun p q ↦ S (e p) (e q) * S₀ (e p) (e q)
  have hr_symm : ∀ p q, r q p = r p q := fun p q ↦ by
    simp only [r]; rw [hS.apply_symm, hS₀.apply_symm]; ring
  have hr_sq : ∀ p q, IsLatticeEdge hw false (e p) (e q) → r p q ^ 2 = 1 := fun p q he ↦ by
    simp only [r, mul_pow, hunit _ _ he, S₀, s₁,
      latticeSignMatrix_sq_eq_one_of_isLatticeEdge he, mul_one]
  have hr_cycle : ∀ {L : ℕ} (c : Fin L → Fin (2 * m) × Fin N),
      (∏ t : Fin L, r (c t) (c (finNext t))) =
        cycleOrientationParity (fun a b ↦ S a b) (e ∘ c) *
          cycleOrientationParity (fun a b ↦ S₀ a b) (e ∘ c) := fun c ↦ by
    simp only [r, cycleOrientationParity_def, Function.comp_apply, Finset.prod_mul_distrib]
  let hstep (t : ℕ) : ℤ :=
    if h : t + 1 < 2 * m then
      r (⟨t, by omega⟩, ⟨0, hN⟩) (⟨t + 1, h⟩, ⟨0, hN⟩)
    else 1
  let vstep (i : Fin (2 * m)) (s : ℕ) : ℤ :=
    if h : s + 1 < N then
      r (i, ⟨s, by omega⟩) (i, ⟨s + 1, h⟩)
    else 1
  let gGrid (p : Fin (2 * m) × Fin N) : ℤ :=
    (∏ t ∈ Finset.range p.1.val, hstep t) * (∏ s ∈ Finset.range p.2.val, vstep p.1 s)
  have hhstep_sq : ∀ t : ℕ, hstep t ^ 2 = 1 := fun t ↦ by
    simp only [hstep]; split_ifs with h
    · exact hr_sq _ _ (isLatticeEdge_of_horiz_succ h ⟨0, hN⟩ hw)
    · norm_num
  have hvstep_sq : ∀ (i : Fin (2 * m)) (s : ℕ), vstep i s ^ 2 = 1 := fun i s ↦ by
    simp only [vstep]; split_ifs with h
    · exact hr_sq _ _ (isLatticeEdge_of_vert_succ i h hw)
    · norm_num
  have hgGrid_sq : ∀ p : Fin (2 * m) × Fin N, gGrid p ^ 2 = 1 := fun p ↦ by
    simp only [gGrid, mul_pow, ← Finset.prod_pow]
    rw [Finset.prod_eq_one (fun t _ ↦ hhstep_sq t),
      Finset.prod_eq_one (fun s _ ↦ hvstep_sq p.1 s), mul_one]
  have hr_vert : ∀ (i : Fin (2 * m)) (j : ℕ) (hj : j + 1 < N),
      r (i, ⟨j, by omega⟩) (i, ⟨j + 1, hj⟩) =
        gGrid (i, ⟨j, by omega⟩) * gGrid (i, ⟨j + 1, hj⟩) := by
    intro i j hj
    have hg1 : gGrid (i, ⟨j + 1, hj⟩) =
        gGrid (i, ⟨j, by omega⟩) * r (i, ⟨j, by omega⟩) (i, ⟨j + 1, hj⟩) := by
      simp only [gGrid, Finset.prod_range_succ, vstep, hj, ↓reduceDIte, mul_assoc]
    exact unit_mul_solve (hgGrid_sq (i, ⟨j, by omega⟩)) hg1
  have hr_horiz : ∀ (j : ℕ) (hj : j < N) (i : ℕ) (hi : i + 1 < 2 * m),
      r (⟨i, by omega⟩, ⟨j, hj⟩) (⟨i + 1, hi⟩, ⟨j, hj⟩) =
        gGrid (⟨i, by omega⟩, ⟨j, hj⟩) * gGrid (⟨i + 1, hi⟩, ⟨j, hj⟩) := by
    intro j; induction j with
    | zero =>
      intro hj i hi
      have hg1 : gGrid (⟨i + 1, hi⟩, ⟨0, hj⟩) =
          gGrid (⟨i, by omega⟩, ⟨0, hj⟩) *
            r (⟨i, by omega⟩, ⟨0, hj⟩) (⟨i + 1, hi⟩, ⟨0, hj⟩) := by
        simp only [gGrid, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, mul_one,
          hstep, hi, ↓reduceDIte]
      exact unit_mul_solve (hgGrid_sq (⟨i, by omega⟩, ⟨0, hj⟩)) hg1
    | succ j ih =>
      intro hj i hi
      let ci : Fin (2 * m - 1) := ⟨i, by omega⟩
      let cj : Fin (N - 1) := ⟨j, by omega⟩
      let c := elemSquareCycle ci cj
      have hS_c : cycleOrientationParity (fun a b ↦ S a b) (e ∘ c) = -1 := hsq ci cj
      have hS₀_c : cycleOrientationParity (fun a b ↦ S₀ a b) (e ∘ c) = -1 := by
        have heq : cycleOrientationParity (fun a b ↦ S₀ a b) (e ∘ c) =
            cycleOrientationParity (latticeKasteleynSign (2 * m) N hw false s₁ 0) c := by
          simp only [cycleOrientationParity_def, Function.comp_apply, S₀, latticeSignMatrix_apply,
            e, Equiv.symm_apply_apply]
        rw [heq]; exact kasteleyn_theorem_C hw false s₁ 0 ci cj
      have hprod : ∏ t : Fin 4, r (c t) (c (finNext t)) = 1 := by
        rw [hr_cycle, hS_c, hS₀_c]; norm_num
      rw [Fin.prod_univ_four] at hprod
      have hf0 : finNext (0 : Fin 4) = 1 := rfl
      have hf1 : finNext (1 : Fin 4) = 2 := rfl
      have hf2 : finNext (2 : Fin 4) = 3 := rfl
      have hf3 : finNext (3 : Fin 4) = 0 := rfl
      rw [hf0, hf1, hf2, hf3] at hprod
      let p00 : Fin (2 * m) × Fin N := (⟨i, by omega⟩, ⟨j, by omega⟩)
      let p01 : Fin (2 * m) × Fin N := (⟨i, by omega⟩, ⟨j + 1, hj⟩)
      let p11 : Fin (2 * m) × Fin N := (⟨i + 1, hi⟩, ⟨j + 1, hj⟩)
      let p10 : Fin (2 * m) × Fin N := (⟨i + 1, hi⟩, ⟨j, by omega⟩)
      have hc0 : c 0 = p00 := rfl
      have hc1 : c 1 = p01 := rfl
      have hc2 : c 2 = p11 := rfl
      have hc3 : c 3 = p10 := rfl
      rw [hc0, hc1, hc2, hc3] at hprod
      have h01 : r p00 p01 = gGrid p00 * gGrid p01 := hr_vert ⟨i, by omega⟩ j hj
      have h11 : r p11 p10 = gGrid p10 * gGrid p11 :=
        (hr_symm p10 p11).trans (hr_vert ⟨i + 1, hi⟩ j hj)
      have h10 : r p10 p00 = gGrid p00 * gGrid p10 :=
        (hr_symm p00 p10).trans (ih (by omega) i hi)
      rw [h01, h11, h10] at hprod
      exact unit_square_solve (hgGrid_sq p00) (hgGrid_sq p01) (hgGrid_sq p10) (hgGrid_sq p11) hprod
  have hr_wrap : hw = true → 2 ≤ m → ∀ (j : ℕ) (hj : j < N),
      r (⟨2 * m - 1, by omega⟩, ⟨j, hj⟩) (⟨0, by omega⟩, ⟨j, hj⟩) =
        gGrid (⟨2 * m - 1, by omega⟩, ⟨j, hj⟩) * gGrid (⟨0, by omega⟩, ⟨j, hj⟩) := by
    intro hhw hm2
    obtain ⟨_, hclass2, hwrapSq⟩ := hwrap hhw
    have hcyl : ∀ p q, S₀ (e p) (e q) = kasteleynCylSign (2 * m) N (-1) p q := fun p q ↦ by
      simp only [S₀, s₁, hhw, ↓reduceIte, latticeSignMatrix_apply, e, Equiv.symm_apply_apply]
      rfl
    intro j; induction j with
    | zero =>
      intro hj
      let c := elemClass2Cycle (m := m) (N := N) ⟨0, hN⟩
      have hS₀_c : cycleOrientationParity (fun a b ↦ S₀ a b) (e ∘ c) = -1 := by
        have heq : cycleOrientationParity (fun a b ↦ S₀ a b) (e ∘ c) =
            cycleOrientationParity (kasteleynCylSign (2 * m) N (-1)) c := by
          simp only [cycleOrientationParity_def, Function.comp_apply, hcyl]
        rw [heq]; exact elemClass2Cycle_parity hm2 (-1) ⟨0, hN⟩
      have hprod : ∏ i : Fin (2 * m), r (c i) (c (finNext i)) = 1 := by
        rw [hr_cycle, hclass2, hS₀_c]; norm_num
      let last : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ last)] at hprod
      have hfn_last : finNext last = ⟨0, by omega⟩ := Fin.ext (by
        rw [finNext_val]; dsimp only [last]
        rw [show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self])
      have hrest : ∏ i ∈ Finset.univ.erase last, r (c i) (c (finNext i)) =
          gGrid (last, ⟨0, hj⟩) := by
        have hg_last : gGrid (last, ⟨0, hj⟩) = ∏ t ∈ Finset.range (2 * m - 1), hstep t := by
          simp only [gGrid, Finset.range_zero, Finset.prod_empty, mul_one, last]
        rw [hg_last]
        refine Finset.prod_bij (fun i _ ↦ i.val)
          (fun i hi ↦ Finset.mem_range.mpr (by
            have hne : i.val ≠ 2 * m - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have := i.isLt; omega))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun t ht ↦ ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ by
              have hval := congrArg Fin.val h; have ht' := Finset.mem_range.mp ht
              change t = 2 * m - 1 at hval; omega, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi ↦ by
            have hne : i.val ≠ 2 * m - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have hi1 : i.val + 1 < 2 * m := by have := i.isLt; omega
            have hfn_i : finNext i = ⟨i.val + 1, hi1⟩ := Fin.ext (by
              rw [finNext_val, Nat.mod_eq_of_lt hi1])
            simp only [hstep, hi1, ↓reduceDIte, hfn_i]; rfl)
      have hclast : c last = (last, ⟨0, hj⟩) := rfl
      have hc0 : c (finNext last) = (⟨0, by omega⟩, ⟨0, hj⟩) := by rw [hfn_last]; rfl
      rw [hrest, hclast, hc0] at hprod
      have hg0 : gGrid (⟨0, by omega⟩, ⟨0, hj⟩) = 1 := by
        simp only [gGrid, Finset.range_zero, Finset.prod_empty, mul_one]
      have hprod' : (1 : ℤ) = gGrid (last, ⟨0, hj⟩) *
          r (last, ⟨0, hj⟩) (⟨0, by omega⟩, ⟨0, hj⟩) := by
        rw [mul_comm]; exact hprod.symm
      rw [hg0, mul_one]
      simpa only [mul_one] using unit_mul_solve (hgGrid_sq (last, ⟨0, hj⟩)) hprod'
    | succ j ih =>
      intro hj
      let c := elemWrapSquareCycle (m := m) (N := N) (by omega) ⟨j, by omega⟩ hj
      have hS_c : cycleOrientationParity (fun a b ↦ S a b) (e ∘ c) = -1 :=
        hwrapSq ⟨j, by omega⟩ hj
      have hS₀_c : cycleOrientationParity (fun a b ↦ S₀ a b) (e ∘ c) = -1 := by
        have heq : cycleOrientationParity (fun a b ↦ S₀ a b) (e ∘ c) =
            cycleOrientationParity (kasteleynCylSign (2 * m) N (-1)) c := by
          simp only [cycleOrientationParity_def, Function.comp_apply, hcyl]
        rw [heq]; exact elemWrapSquareCycle_parity hm2 (by norm_num) ⟨j, by omega⟩ hj
      have hprod : ∏ t : Fin 4, r (c t) (c (finNext t)) = 1 := by
        rw [hr_cycle, hS_c, hS₀_c]; norm_num
      rw [Fin.prod_univ_four] at hprod
      have hf0 : finNext (0 : Fin 4) = 1 := rfl
      have hf1 : finNext (1 : Fin 4) = 2 := rfl
      have hf2 : finNext (2 : Fin 4) = 3 := rfl
      have hf3 : finNext (3 : Fin 4) = 0 := rfl
      rw [hf0, hf1, hf2, hf3] at hprod
      let qL0 : Fin (2 * m) × Fin N := (⟨2 * m - 1, by omega⟩, ⟨j, by omega⟩)
      let q00 : Fin (2 * m) × Fin N := (⟨0, by omega⟩, ⟨j, by omega⟩)
      let q01 : Fin (2 * m) × Fin N := (⟨0, by omega⟩, ⟨j + 1, hj⟩)
      let qL1 : Fin (2 * m) × Fin N := (⟨2 * m - 1, by omega⟩, ⟨j + 1, hj⟩)
      have hc0 : c 0 = qL0 := rfl
      have hc1 : c 1 = q00 := rfl
      have hc2 : c 2 = q01 := rfl
      have hc3 : c 3 = qL1 := rfl
      rw [hc0, hc1, hc2, hc3] at hprod
      have h0 : r qL0 q00 = gGrid qL0 * gGrid q00 := ih (by omega)
      have h1 : r q00 q01 = gGrid q00 * gGrid q01 := hr_vert ⟨0, by omega⟩ j hj
      have h2 : r q01 qL1 = r qL1 q01 := hr_symm qL1 q01
      have h3 : r qL1 qL0 = gGrid qL0 * gGrid qL1 :=
        (hr_symm qL0 qL1).trans (hr_vert ⟨2 * m - 1, by omega⟩ j hj)
      rw [h0, h1, h2, h3] at hprod
      exact unit_wrap_square_solve (hgGrid_sq qL0) (hgGrid_sq q00) (hgGrid_sq q01)
        (hgGrid_sq qL1) hprod
  refine ⟨fun u ↦ gGrid (e.symm u), fun u ↦ hgGrid_sq (e.symm u), fun u v he ↦ ?_⟩
  have hr_uv : r (e.symm u) (e.symm v) = gGrid (e.symm u) * gGrid (e.symm v) := by
    have hcases := isLatticeEdge_cases he
    change r ((evenGridEquiv m N).symm u) ((evenGridEquiv m N).symm v) =
      gGrid ((evenGridEquiv m N).symm u) * gGrid ((evenGridEquiv m N).symm v)
    rcases hpu_eq : (evenGridEquiv m N).symm u with ⟨i₁, j₁⟩
    rcases hpv_eq : (evenGridEquiv m N).symm v with ⟨i₂, j₂⟩
    rw [hpu_eq, hpv_eq] at hcases; dsimp only at hcases
    have hi₁lt := i₁.isLt; have hi₂lt := i₂.isLt; have hj₁lt := j₁.isLt; have hj₂lt := j₂.isLt
    rcases hcases with ⟨h2, h1⟩ | ⟨h1, h2⟩
    · subst h2
      rcases h1 with h | h | ⟨hhw, hm3, ⟨hlast, h0⟩ | ⟨hlast, h0⟩⟩
      · have hi₂ : i₂ = ⟨i₁.val + 1, by omega⟩ := Fin.ext h.symm
        rw [hi₂]; exact hr_horiz j₁.val j₁.isLt i₁.val (by omega)
      · have hi₁ : i₁ = ⟨i₂.val + 1, by omega⟩ := Fin.ext h.symm
        rw [hi₁, hr_symm, Int.mul_comm]; exact hr_horiz j₁.val j₁.isLt i₂.val (by omega)
      · have hm2 : 2 ≤ m := by omega
        have hi₁ : i₁ = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hi₂ : i₂ = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi₁, hi₂]; exact hr_wrap hhw hm2 j₁.val j₁.isLt
      · have hm2 : 2 ≤ m := by omega
        have hi₁ : i₁ = ⟨0, by omega⟩ := Fin.ext h0
        have hi₂ : i₂ = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi₁, hi₂, hr_symm, Int.mul_comm]; exact hr_wrap hhw hm2 j₁.val j₁.isLt
    · subst h1
      rcases h2 with h | h
      · have hj₂ : j₂ = ⟨j₁.val + 1, by omega⟩ := Fin.ext h.symm
        rw [hj₂]; exact hr_vert i₁ j₁.val (by omega)
      · have hj₁ : j₁ = ⟨j₂.val + 1, by omega⟩ := Fin.ext h.symm
        rw [hj₁, hr_symm, Int.mul_comm]; exact hr_vert i₁ j₂.val (by omega)
  have hr_def : r (e.symm u) (e.symm v) = S₀ u v * S u v := by
    simp only [r, e, Equiv.apply_symm_apply, mul_comm]
  have hS₀_sq : S₀ u v ^ 2 = 1 := latticeSignMatrix_sq_eq_one_of_isLatticeEdge he
  rw [hr_def] at hr_uv
  have hres := unit_mul_solve hS₀_sq hr_uv.symm
  rw [mul_comm (S₀ u v)] at hres
  exact hres

/-- **Planar vertex-gauge equivalence**: any alternating unit sign matrix `S` on the planar
rectangular lattice `G(2m, N)` whose elementary unit squares all have clockwise orientation parity
`-1` is vertex-gauge equivalent to the canonical Kasteleyn orientation
`latticeSignMatrix m N false false 0 0`. -/
theorem gauge_eq_of_planar_squares {m N : ℕ}
    {S : Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) ℤ} (hS : S.IsAlternating)
    (hunit : ∀ u v : Fin (2 * (m * N)), IsLatticeEdge false false u v → S u v ^ 2 = 1)
    (hsq : ∀ (i : Fin (2 * m - 1)) (j : Fin (N - 1)),
      cycleOrientationParity (fun a b ↦ S a b)
        (evenGridEquiv m N ∘ elemSquareCycle i j) = -1) :
    ∃ g : Fin (2 * (m * N)) → ℤ,
      (∀ u : Fin (2 * (m * N)), g u ^ 2 = 1) ∧
      ∀ u v : Fin (2 * (m * N)), IsLatticeEdge false false u v →
        S u v = g u * g v * latticeSignMatrix m N false false 0 0 u v := by
  by_cases hpos : 0 < m ∧ 0 < N
  · simpa using gauge_eq_of_squares_aux hpos.1 hpos.2 false hS hunit hsq (fun h ↦ by cases h)
  · refine ⟨fun _ ↦ 1, fun _ ↦ by norm_num, fun u _ _ ↦ ?_⟩
    have h0 : 2 * (m * N) = 0 := by
      rcases not_and_or.mp hpos with hm | hN <;>
        [have := Nat.eq_zero_of_not_pos hm; have := Nat.eq_zero_of_not_pos hN] <;> simp [this]
    exact Fin.elim0 (h0 ▸ u)

/-- **Cylindrical vertex-gauge equivalence**: on `G(2m, N)` (`2 ≤ m`, `1 ≤ N`) with horizontal
periodic boundary conditions, any alternating unit sign matrix `S` whose elementary squares,
horizontal-wrap squares, and column-`0` class-2 cycle all have orientation parity `-1` is
vertex-gauge equivalent to the choice-2 Kasteleyn orientation
`latticeSignMatrix m N true false (-1) 0`. -/
theorem gauge_eq_of_cyl_squares {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N)
    {S : Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) ℤ} (hS : S.IsAlternating)
    (hunit : ∀ u v : Fin (2 * (m * N)), IsLatticeEdge true false u v → S u v ^ 2 = 1)
    (hsq : ∀ (i : Fin (2 * m - 1)) (j : Fin (N - 1)),
      cycleOrientationParity (fun a b ↦ S a b)
        (evenGridEquiv m N ∘ elemSquareCycle i j) = -1)
    (hwrapSq : ∀ (j : Fin N) (hj : j.val + 1 < N),
      cycleOrientationParity (fun a b ↦ S a b)
        (evenGridEquiv m N ∘ elemWrapSquareCycle (by omega) j hj) = -1)
    (hclass2 : cycleOrientationParity (fun a b ↦ S a b)
      (evenGridEquiv m N ∘ elemClass2Cycle ⟨0, hN⟩) = -1) :
    ∃ g : Fin (2 * (m * N)) → ℤ,
      (∀ u : Fin (2 * (m * N)), g u ^ 2 = 1) ∧
      ∀ u v : Fin (2 * (m * N)), IsLatticeEdge true false u v →
        S u v = g u * g v * latticeSignMatrix m N true false (-1) 0 u v := by
  simpa using gauge_eq_of_squares_aux (by omega : 0 < m) (by omega : 0 < N) true hS hunit hsq
    (fun _ ↦ ⟨hm, hclass2, hwrapSq⟩)

/-- **Vertex-gauge invariance of `cycleOrientationParity`**: multiplying edge signs along a cycle
`v` by `g (v i) * g (v (finNext i))` with `g (v i) ^ 2 = 1` preserves `cycleOrientationParity`. -/
theorem cycleOrientationParity_gauge_inv {α : Type*} {L : ℕ} (S S₀ : α → α → ℤ)
    (g : α → ℤ) (v : Fin L → α)
    (hg : ∀ i : Fin L, g (v i) ^ 2 = 1)
    (heq : ∀ i : Fin L, S (v i) (v (finNext i)) =
      g (v i) * g (v (finNext i)) * S₀ (v i) (v (finNext i))) :
    cycleOrientationParity S v = cycleOrientationParity S₀ v := by
  rw [cycleOrientationParity_def, cycleOrientationParity_def]
  have hshift : ∏ i : Fin L, g (v (finNext i)) = ∏ i : Fin L, g (v i) :=
    Equiv.prod_comp (Equiv.ofBijective _ (finNext_bijective L)) (fun i ↦ g (v i))
  calc
    ∏ i : Fin L, S (v i) (v (finNext i))
        = ∏ i : Fin L, (g (v i) * g (v (finNext i)) * S₀ (v i) (v (finNext i))) :=
      Finset.prod_congr rfl fun i _ ↦ heq i
    _ = ((∏ i : Fin L, g (v i)) * (∏ i : Fin L, g (v (finNext i)))) *
          ∏ i : Fin L, S₀ (v i) (v (finNext i)) := by
      simp only [Finset.prod_mul_distrib]
    _ = ((∏ i : Fin L, g (v i)) * (∏ i : Fin L, g (v i))) *
          ∏ i : Fin L, S₀ (v i) (v (finNext i)) := by
      rw [hshift]
    _ = (∏ i : Fin L, g (v i) ^ 2) * ∏ i : Fin L, S₀ (v i) (v (finNext i)) := by
      rw [← Finset.prod_mul_distrib]; simp only [sq]
    _ = ∏ i : Fin L, S₀ (v i) (v (finNext i)) := by
      rw [Finset.prod_eq_one fun i _ ↦ hg i, one_mul]

private lemma termSign_standard_eq_one {m N : ℕ} (hw : Bool)
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching hw false M) :
    termSign (latticeSignMatrix m N hw false (if hw then -1 else 0) 0) M = 1 := by
  cases hw
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [lattice_termSign_eq 0 0 hM, horizWrapCount_eq_zero_of_false hM,
      vertWrapCount_eq_zero_of_false hM]
    simp
  · simp only [↓reduceIte]
    rw [lattice_termSign_eq (-1) 0 hM, vertWrapCount_eq_zero_of_false hM]
    simp [← mul_pow]

private lemma transitionCycle_isLatticeEdge {m N k : ℕ} {hw : Bool}
    {M₁ M₂ : PerfectMatching (Fin (2 * (m * N)))}
    (hM₁ : IsLatticeMatching hw false M₁) (hM₂ : IsLatticeMatching hw false M₂)
    {v : Fin (2 * k) → Fin (2 * (m * N))} (htc : IsTransitionCycle M₁ M₂ v) (i : Fin (2 * k)) :
    IsLatticeEdge hw false (v i) (v (finNext i)) := by
  have ⟨_, _, hM₁_cyc, hM₂_cyc⟩ := (isTransitionCycle_iff M₁ M₂ v).mp htc
  by_cases h0 : i.val % 2 = 0
  · let j : Fin k := ⟨i.val / 2, by omega⟩
    have hi : i = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    have hfn : finNext i = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by
      rw [finNext_val, Nat.mod_eq_of_lt (by omega)]; dsimp [j]; omega)
    have hstep : M₁.val (v i) = v (finNext i) := by
      have h1 := hM₁_cyc j; rwa [← hi, ← hfn] at h1
    rw [← hstep]
    exact (isLatticeEdge_iff hw false _ _).mpr ((isLatticeMatching_iff hw false M₁).mp hM₁ _)
  · let j : Fin k := ⟨i.val / 2, by omega⟩
    have hi : i = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    have hstep : M₂.val (v i) = v (finNext i) := by
      have h2 := hM₂_cyc j; rwa [← hi] at h2
    rw [← hstep]
    exact (isLatticeEdge_iff hw false _ _).mpr ((isLatticeMatching_iff hw false M₂).mp hM₂ _)

/-- **Standard Kasteleyn orientation transition-cycle parity**: under the canonical planar
(`hw = false, s₁ = 0`) or choice-2 cylindrical (`hw = true, s₁ = -1`) Kasteleyn sign matrix `S₀`,
every transition cycle between two `(hw, false)` lattice perfect matchings has orientation parity
`-1`. -/
theorem cycleOrientationParity_standard_eq_neg_one {m N k : ℕ} (hw : Bool)
    {M₁ M₂ : PerfectMatching (Fin (2 * (m * N)))}
    (hM₁ : IsLatticeMatching hw false M₁) (hM₂ : IsLatticeMatching hw false M₂)
    (v : Fin (2 * k) → Fin (2 * (m * N))) (htc : IsTransitionCycle M₁ M₂ v) :
    cycleOrientationParity
      (fun a b ↦ latticeSignMatrix m N hw false (if hw then -1 else 0) 0 a b) v = -1 := by
  have ⟨hk2, hv_inj, hM₁_cyc, hM₂_cyc⟩ := (isTransitionCycle_iff M₁ M₂ v).mp htc
  let S₀ := latticeSignMatrix m N hw false (if hw then -1 else 0) 0
  let M₁' := flipAlongCycle M₁ v hv_inj
  have hM₁'_ag : ∀ i : Fin (2 * k), M₁'.val (v i) = M₂.val (v i) := fun i ↦ by
    by_cases h0 : i.val % 2 = 0
    · let j : Fin k := if i.val / 2 = 0 then ⟨k - 1, by omega⟩ else ⟨i.val / 2 - 1, by omega⟩
      have h2 : finNext (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) = i := Fin.ext (by
        simp only [finNext_val, j]; split_ifs
        · rw [show 2 * (k - 1) + 1 + 1 = 2 * k by omega, Nat.mod_self]; omega
        · rw [show 2 * (i.val / 2 - 1) + 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt])
      exact (M₁'.apply_eq_of_apply_eq ((flipAlongCycle_odd M₁ v hv_inj hM₁_cyc j).trans
        (congrArg v h2))).trans
        (M₂.apply_eq_of_apply_eq ((hM₂_cyc j).trans (congrArg v h2))).symm
    · let j : Fin k := ⟨i.val / 2, by omega⟩
      rw [show i = ⟨2 * j.val + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega),
        flipAlongCycle_odd M₁ v hv_inj hM₁_cyc j, hM₂_cyc j]
  have hM₁' : IsLatticeMatching hw false M₁' := by
    rw [isLatticeMatching_iff]; intro u
    by_cases hu : u ∈ Set.range v
    · rcases hu with ⟨i, rfl⟩
      rw [hM₁'_ag i]; exact (isLatticeMatching_iff hw false M₂).mp hM₂ (v i)
    · rw [flipAlongCycle_of_notMem M₁ v hv_inj hM₁_cyc hu]
      exact (isLatticeMatching_iff hw false M₁).mp hM₁ u
  have hunit : ∀ j : Fin k,
      S₀ (v ⟨2 * j.val, by omega⟩) (v ⟨2 * j.val + 1, by omega⟩) ^ 2 = 1 := fun j ↦ by
    rw [← hM₁_cyc j]
    exact latticeSignMatrix_sq_eq_one_of_isLatticeEdge
      ((isLatticeEdge_iff hw false _ _).mpr ((isLatticeMatching_iff hw false M₁).mp hM₁ _))
  have hflip := termSign_flipAlongCycle (by omega : 1 ≤ k)
    (isAlternating_latticeSignMatrix m N hw false (if hw then -1 else 0) 0) M₁ v hv_inj hM₁_cyc
    hunit
  have ht1 : termSign S₀ M₁ = 1 := termSign_standard_eq_one hw hM₁
  have ht2 : termSign S₀ M₁' = 1 := termSign_standard_eq_one hw hM₁'
  change termSign S₀ M₁' = -cycleOrientationParity (fun a b ↦ S₀ a b) v * termSign S₀ M₁ at hflip
  rw [ht1, ht2, mul_one] at hflip
  exact neg_eq_iff_eq_neg.mp hflip.symm

/-- **Planar Kasteleyn Theorem D (Section 3.2, L1190)**: on `G(2m, N)` with free boundary
conditions, if an alternating unit sign matrix `S` makes every elementary unit square clockwise
odd (`cycleOrientationParity = -1`), then every transition cycle `v` between any two planar lattice
perfect matchings `M₁, M₂` has `cycleOrientationParity S v = -1`. -/
theorem kasteleyn_theorem_D {m N k : ℕ}
    {S : Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) ℤ} (hS : S.IsAlternating)
    (hunit : ∀ u v : Fin (2 * (m * N)), IsLatticeEdge false false u v → S u v ^ 2 = 1)
    (hsq : ∀ (i : Fin (2 * m - 1)) (j : Fin (N - 1)),
      cycleOrientationParity (fun a b ↦ S a b)
        (evenGridEquiv m N ∘ elemSquareCycle i j) = -1)
    {M₁ M₂ : PerfectMatching (Fin (2 * (m * N)))}
    (hM₁ : IsLatticeMatching false false M₁) (hM₂ : IsLatticeMatching false false M₂)
    (v : Fin (2 * k) → Fin (2 * (m * N))) (htc : IsTransitionCycle M₁ M₂ v) :
    cycleOrientationParity (fun a b ↦ S a b) v = -1 := by
  obtain ⟨g, hg, hgauge⟩ := gauge_eq_of_planar_squares hS hunit hsq
  rw [cycleOrientationParity_gauge_inv (fun a b ↦ S a b)
    (fun a b ↦ latticeSignMatrix m N false false 0 0 a b) g v (fun i ↦ hg (v i))
    (fun i ↦ hgauge _ _ (transitionCycle_isLatticeEdge hM₁ hM₂ htc i))]
  simpa using cycleOrientationParity_standard_eq_neg_one false hM₁ hM₂ v htc

/-- **Pfaffian corollary of planar Kasteleyn Theorem D (Section 3.2, eq. 1205)**: for any
alternating unit sign matrix `S` satisfying the hypotheses of `kasteleyn_theorem_D` and any
reference planar lattice matching `C₀`, `Pf(S ⊙ W_F) = termSign S C₀ * hafnian W_F`. -/
theorem kasteleyn_theorem_D_pfaffian {R : Type*} [CommRing R] {m N : ℕ}
    {S : Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) ℤ} (hS : S.IsAlternating)
    (hunit : ∀ u v : Fin (2 * (m * N)), IsLatticeEdge false false u v → S u v ^ 2 = 1)
    (hsq : ∀ (i : Fin (2 * m - 1)) (j : Fin (N - 1)),
      cycleOrientationParity (fun a b ↦ S a b)
        (evenGridEquiv m N ∘ elemSquareCycle i j) = -1)
    (z₁ z₂ : R) (C₀ : PerfectMatching (Fin (2 * (m * N))))
    (hC₀ : IsLatticeMatching false false C₀) :
    let W := latticeWeightMatrix m N false false z₁ z₂
    let A : Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) R :=
      Matrix.of fun u v ↦ (S u v : R) * W u v
    ∃ hA : A.IsAlternating, hA.pfaffian = (termSign S C₀ : R) * hafnian W :=
  kasteleyn_theorem_A_prime hS (latticeWeightMatrix m N false false z₁ z₂)
    (latticeWeightMatrix_transpose m N false false z₁ z₂) C₀
    (fun u ↦ hunit u (C₀.val u)
      ((isLatticeEdge_iff false false _ _).mpr ((isLatticeMatching_iff false false C₀).mp hC₀ u)))
    (fun M hM k v htc ↦ by
      have hMl : IsLatticeMatching false false M := by
        by_contra hnot; exact hM (matchingWeight_latticeWeightMatrix_eq_zero_of_not_lattice hnot)
      exact kasteleyn_theorem_D hS hunit hsq hC₀ hMl v htc)

/-- **Cylindrical Kasteleyn Theorem E (Section 3.4, L1647)**: on `G(2m, N)` (`2 ≤ m`, `1 ≤ N`)
with horizontal periodic boundary conditions, if an alternating unit sign matrix `S` makes every
elementary square, every horizontal-wrap square, and the column-`0` elementary class-2 cycle
clockwise odd (`cycleOrientationParity = -1`), then every transition cycle `v` (class 1 or class 2)
between any two cylindrical lattice perfect matchings `M₁, M₂` has
`cycleOrientationParity S v = -1`. -/
theorem kasteleyn_theorem_E {m N k : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N)
    {S : Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) ℤ} (hS : S.IsAlternating)
    (hunit : ∀ u v : Fin (2 * (m * N)), IsLatticeEdge true false u v → S u v ^ 2 = 1)
    (hsq : ∀ (i : Fin (2 * m - 1)) (j : Fin (N - 1)),
      cycleOrientationParity (fun a b ↦ S a b)
        (evenGridEquiv m N ∘ elemSquareCycle i j) = -1)
    (hwrapSq : ∀ (j : Fin N) (hj : j.val + 1 < N),
      cycleOrientationParity (fun a b ↦ S a b)
        (evenGridEquiv m N ∘ elemWrapSquareCycle (by omega) j hj) = -1)
    (hclass2 : cycleOrientationParity (fun a b ↦ S a b)
      (evenGridEquiv m N ∘ elemClass2Cycle ⟨0, hN⟩) = -1)
    {M₁ M₂ : PerfectMatching (Fin (2 * (m * N)))}
    (hM₁ : IsLatticeMatching true false M₁) (hM₂ : IsLatticeMatching true false M₂)
    (v : Fin (2 * k) → Fin (2 * (m * N))) (htc : IsTransitionCycle M₁ M₂ v) :
    cycleOrientationParity (fun a b ↦ S a b) v = -1 := by
  obtain ⟨g, hg, hgauge⟩ := gauge_eq_of_cyl_squares hm hN hS hunit hsq hwrapSq hclass2
  rw [cycleOrientationParity_gauge_inv (fun a b ↦ S a b)
    (fun a b ↦ latticeSignMatrix m N true false (-1) 0 a b) g v (fun i ↦ hg (v i))
    (fun i ↦ hgauge _ _ (transitionCycle_isLatticeEdge hM₁ hM₂ htc i))]
  simpa using cycleOrientationParity_standard_eq_neg_one true hM₁ hM₂ v htc

/-- **Pfaffian corollary of cylindrical Kasteleyn Theorem E (Section 3.4, L1665)**: for any
alternating unit sign matrix `S` satisfying the hypotheses of `kasteleyn_theorem_E` and any
reference cylindrical lattice matching `C₀`, `Pf(S ⊙ W_C) = termSign S C₀ * hafnian W_C`. -/
theorem kasteleyn_theorem_E_pfaffian {R : Type*} [CommRing R] {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N)
    {S : Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) ℤ} (hS : S.IsAlternating)
    (hunit : ∀ u v : Fin (2 * (m * N)), IsLatticeEdge true false u v → S u v ^ 2 = 1)
    (hsq : ∀ (i : Fin (2 * m - 1)) (j : Fin (N - 1)),
      cycleOrientationParity (fun a b ↦ S a b)
        (evenGridEquiv m N ∘ elemSquareCycle i j) = -1)
    (hwrapSq : ∀ (j : Fin N) (hj : j.val + 1 < N),
      cycleOrientationParity (fun a b ↦ S a b)
        (evenGridEquiv m N ∘ elemWrapSquareCycle (by omega) j hj) = -1)
    (hclass2 : cycleOrientationParity (fun a b ↦ S a b)
      (evenGridEquiv m N ∘ elemClass2Cycle ⟨0, hN⟩) = -1)
    (z₁ z₂ : R) (C₀ : PerfectMatching (Fin (2 * (m * N))))
    (hC₀ : IsLatticeMatching true false C₀) :
    let W := latticeWeightMatrix m N true false z₁ z₂
    let A : Matrix (Fin (2 * (m * N))) (Fin (2 * (m * N))) R :=
      Matrix.of fun u v ↦ (S u v : R) * W u v
    ∃ hA : A.IsAlternating, hA.pfaffian = (termSign S C₀ : R) * hafnian W :=
  kasteleyn_theorem_A_prime hS (latticeWeightMatrix m N true false z₁ z₂)
    (latticeWeightMatrix_transpose m N true false z₁ z₂) C₀
    (fun u ↦ hunit u (C₀.val u)
      ((isLatticeEdge_iff true false _ _).mpr ((isLatticeMatching_iff true false C₀).mp hC₀ u)))
    (fun M hM k v htc ↦ by
      have hMl : IsLatticeMatching true false M := by
        by_contra hnot; exact hM (matchingWeight_latticeWeightMatrix_eq_zero_of_not_lattice hnot)
      exact kasteleyn_theorem_E hm hN hS hunit hsq hwrapSq hclass2 hC₀ hMl v htc)

/-- **Joint intended-domain non-vacuity of `kasteleyn_theorem_E`**: for all `2 ≤ m` and `1 ≤ N`,
the choice-2 cylindrical Kasteleyn sign matrix `latticeSignMatrix m N true false (-1) 0` satisfies
every hypothesis of `kasteleyn_theorem_E`. -/
theorem kasteleyn_theorem_E_nonvacuous {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) :
    let S := latticeSignMatrix m N true false (-1) 0
    S.IsAlternating ∧
    (∀ u v : Fin (2 * (m * N)), IsLatticeEdge true false u v → S u v ^ 2 = 1) ∧
    (∀ (i : Fin (2 * m - 1)) (j : Fin (N - 1)),
      cycleOrientationParity (fun a b ↦ S a b)
        (evenGridEquiv m N ∘ elemSquareCycle i j) = -1) ∧
    (∀ (j : Fin N) (hj : j.val + 1 < N),
      cycleOrientationParity (fun a b ↦ S a b)
        (evenGridEquiv m N ∘ elemWrapSquareCycle (by omega) j hj) = -1) ∧
    cycleOrientationParity (fun a b ↦ S a b)
      (evenGridEquiv m N ∘ elemClass2Cycle ⟨0, hN⟩) = -1 := by
  refine ⟨isAlternating_latticeSignMatrix m N true false (-1) 0,
    fun u v he ↦ by simpa using latticeSignMatrix_sq_eq_one_of_isLatticeEdge (hw := true) he,
    fun i j ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · have heq : cycleOrientationParity (fun a b ↦ latticeSignMatrix m N true false (-1) 0 a b)
        (evenGridEquiv m N ∘ elemSquareCycle i j) =
        cycleOrientationParity (latticeKasteleynSign (2 * m) N true false (-1) 0)
          (elemSquareCycle i j) := by
      simp only [cycleOrientationParity_def, Function.comp_apply, latticeSignMatrix_apply,
        Equiv.symm_apply_apply]
    rw [heq]; exact kasteleyn_theorem_C true false (-1) 0 i j
  · have heq : cycleOrientationParity (fun a b ↦ latticeSignMatrix m N true false (-1) 0 a b)
        (evenGridEquiv m N ∘ elemWrapSquareCycle (by omega) j hj) =
        cycleOrientationParity (kasteleynCylSign (2 * m) N (-1))
          (elemWrapSquareCycle (by omega) j hj) := by
      simp only [cycleOrientationParity_def, Function.comp_apply, latticeSignMatrix_apply,
        Equiv.symm_apply_apply]
      rfl
    rw [heq]; exact elemWrapSquareCycle_parity hm (by norm_num) j hj
  · have heq : cycleOrientationParity (fun a b ↦ latticeSignMatrix m N true false (-1) 0 a b)
        (evenGridEquiv m N ∘ elemClass2Cycle ⟨0, hN⟩) =
        cycleOrientationParity (kasteleynCylSign (2 * m) N (-1)) (elemClass2Cycle ⟨0, hN⟩) := by
      simp only [cycleOrientationParity_def, Function.comp_apply, latticeSignMatrix_apply,
        Equiv.symm_apply_apply]
      rfl
    rw [heq]; exact elemClass2Cycle_parity hm (-1) ⟨0, hN⟩

end Papers.arxiv_2504_09661
