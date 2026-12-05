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

/-!
# Infinite-Cylinder Intermediate Defect Hamiltonians and D x D Fusion

Formalizes the intermediate cylinder defect Hamiltonians of End Matter (L1533–1604) and
Supplemental Material Sec. II.C (Eqs. S35–S38, L3131–3156), together with the finite-window
$\mathcal{D} \times \mathcal{D} = \bigotimes (1 \oplus \eta^{\mathrm{row}})$ fusion theorem
(Eqs. `eq:DxD_fusion` and `eq:D-fusion`, L1147–1186, L1563) on `cylSpace Lx`.
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

section IntermediateDefectHamiltonians

private lemma lpConj_mul {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (u v : unitary A) (x : A) : Unitary.conjStarAlgAut ℂ A (u * v) x =
      Unitary.conjStarAlgAut ℂ A u (Unitary.conjStarAlgAut ℂ A v x) := by rw [map_mul]; rfl

private lemma lpConj_star {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (u : unitary A) (x : A) :
    Unitary.conjStarAlgAut ℂ A (star u) (Unitary.conjStarAlgAut ℂ A u x) = x := by
  rw [← lpConj_mul, Unitary.star_mul_self, map_one]; rfl

private lemma cylLocalHam_eq_sum {Lx : ℕ} [NeZero Lx] (hLx : 3 ≤ Lx) (R : ℕ) (g : ℝ) :
    cylLocalHam (Lx := Lx) R g = ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • cylExtPlaquette (i, j) + (g : ℂ) • cylX (i, j)) := by
  refine (Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylU (R + 3))).injective ?_
  change Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylU (R + 3))
      (cylLocalHam R g) =
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylU (R + 3))
      (∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
        ((g⁻¹ : ℂ) • cylExtPlaquette (i, j) + (g : ℂ) • cylX (i, j)))
  rw [conjStarAlgAut_cylU_cylLocalHam hLx (le_refl (R + 3)) g, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mem_lpWindow] at hj
  rw [map_add, map_smul, map_smul, conjStarAlgAut_cylU_cylExtPlaquette hLx i (by omega),
    conjStarAlgAut_cylU_cylX hLx i (by omega)]

private lemma noncommProd_czPair_mul_self {Λ : Type*} (S : Finset ℤ) (f g : ℤ → Λ)
    (hcomm : (↑S : Set ℤ).Pairwise (Function.onFun Commute
      (fun j ↦ lpCzUnitary (f j) (g (j + 1)) * lpCzUnitary (f j) (g j)))) :
    S.noncommProd (fun j ↦ lpCzUnitary (f j) (g (j + 1)) * lpCzUnitary (f j) (g j)) hcomm *
      S.noncommProd (fun j ↦ lpCzUnitary (f j) (g (j + 1)) * lpCzUnitary (f j) (g j)) hcomm =
      1 := by
  classical
  let F : ℤ → unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
    fun j ↦ lpCzUnitary (f j) (g (j + 1)) * lpCzUnitary (f j) (g j)
  change S.noncommProd F hcomm * S.noncommProd F hcomm = 1
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      have hcomm' : (↑S : Set ℤ).Pairwise (Function.onFun Commute F) :=
        hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert a S))
      have hFa_sq : F a * F a = 1 := by
        dsimp only [F]
        rw [mul_assoc (lpCzUnitary (f a) (g (a + 1))), ← mul_assoc (lpCzUnitary (f a) (g a)),
          (lpCzUnitary_mul_comm (f a) (g a) (f a) (g (a + 1))).eq, mul_assoc,
          lpCzUnitary_mul_self, mul_one, lpCzUnitary_mul_self]
      have hc : Commute (F a) (S.noncommProd F hcomm') :=
        Finset.noncommProd_commute S F hcomm' (F a) fun b _ ↦
          (lpCzUnitary_mul_comm _ _ _ _).mul_left (lpCzUnitary_mul_comm _ _ _ _) |>.mul_right
            ((lpCzUnitary_mul_comm _ _ _ _).mul_left (lpCzUnitary_mul_comm _ _ _ _))
      have hins : (insert a S).noncommProd F hcomm = F a * S.noncommProd F hcomm' :=
        Finset.noncommProd_insert_of_notMem S a F hcomm ha
      calc (insert a S).noncommProd F hcomm * (insert a S).noncommProd F hcomm
          = (F a * S.noncommProd F hcomm') * (F a * S.noncommProd F hcomm') := by rw [hins]
        _ = F a * (S.noncommProd F hcomm' * F a) * S.noncommProd F hcomm' := by
              simp only [mul_assoc]
        _ = (F a * F a) * (S.noncommProd F hcomm' * S.noncommProd F hcomm') := by
              rw [← hc.eq]; simp only [mul_assoc]
        _ = 1 := by rw [hFa_sq, one_mul, ih hcomm']

private lemma cylUFlip_mul_self (Lx N : ℕ) :
    cylUFlip (Lx := Lx) N * cylUFlip N = 1 := by
  rw [cylUFlip_eq_prod]
  exact noncommProd_czPair_mul_self (lpWindow N) Sum.inr (fun j ↦ Sum.inl ((0 : ZMod Lx), j)) _

private lemma cylUStart_eq_flip_mul_startPrime (Lx N : ℕ) :
    cylUStart (Lx := Lx) N = cylUFlip N * cylUStartPrime N := by
  rw [cylUStartPrime_eq_flip_mul_start, ← mul_assoc, cylUFlip_mul_self, one_mul]

private lemma cylAncX_mul_cylZ_comm {Lx : ℕ} (j : ℤ) (q : ZMod Lx × ℤ) :
    cylAncX j * cylZ q = cylZ q * cylAncX j := by
  rw [cylAncX_def, cylZ_def, ← lpPauliXProdOp_singleton, ← lpPauliZProdOp_singleton,
    lpPauliXProdOp_mul_lpPauliZProdOp_comm]
  have hinter : ({Sum.inr j} : Finset (CylSite Lx)) ∩ {Sum.inl q} = ∅ := by ext s; simp
  rw [hinter, Finset.card_empty, pow_zero, one_smul]

/-- Helper rewriting `cylAncX j * cylZ (0, j) * cylZ (0, j + 1)` into paper order. -/
lemma cylAncX_mul_zPair_eq {Lx : ℕ} (j : ℤ) :
    cylAncX (Lx := Lx) j * cylZ (0, j) * cylZ (0, j + 1) =
      cylZ (0, j) * cylZ (0, j + 1) * cylAncX j := by
  rw [cylAncX_mul_cylZ_comm, mul_assoc, cylAncX_mul_cylZ_comm, ← mul_assoc]

/-- Helper rewriting `lpPauliZProdOp {Sum.inr j, Sum.inr (j - 1), Sum.inl (1, j),
Sum.inl (1, j - 1)}` into a product of `cylAncZ` and `cylZ` generators (Eq. S37 / S38). -/
lemma lpPauliZProdOp_defectRight_eq {Lx : ℕ} (j : ℤ) :
    lpPauliZProdOp {Sum.inr j, Sum.inr (j - 1), Sum.inl ((1 : ZMod Lx), j),
        Sum.inl ((1 : ZMod Lx), j - 1)} =
      cylAncZ j * cylAncZ (j - 1) * cylZ (1, j) * cylZ (1, j - 1) := by
  have h1 : (Sum.inr j : CylSite Lx) ∉ ({Sum.inr (j - 1), Sum.inl (1, j),
      Sum.inl (1, j - 1)} : Finset (CylSite Lx)) := by simp; omega
  have h2 : (Sum.inr (j - 1) : CylSite Lx) ∉ ({Sum.inl (1, j),
      Sum.inl (1, j - 1)} : Finset (CylSite Lx)) := by simp
  have h3 : (Sum.inl ((1 : ZMod Lx), j) : CylSite Lx) ∉
      ({Sum.inl ((1 : ZMod Lx), j - 1)} : Finset (CylSite Lx)) := by simp; omega
  have hstep : ∀ (a : CylSite Lx) (s : Finset (CylSite Lx)), a ∉ s →
      lpPauliZProdOp (insert a s) = lpPauliZOp a * lpPauliZProdOp s := fun a s ha ↦ by
    have hs : symmDiff ({a} : Finset (CylSite Lx)) s = insert a s := by
      ext k; by_cases hk : k = a <;> simp [Finset.mem_symmDiff, hk, ha]
    rw [← hs, ← lpPauliZProdOp_mul, lpPauliZProdOp_singleton]
  rw [hstep _ _ h1, hstep _ _ h2, hstep _ _ h3, lpPauliZProdOp_singleton, ← mul_assoc, ← mul_assoc,
    cylAncZ_def, cylAncZ_def, cylZ_def, cylZ_def]

/-- Stage 1a intermediate cylinder defect Hamiltonian $H^{\mathcal{D}_L, \bar 0;
\mathcal{D}_R, \bar 0}_c[g]$ on `lpWindow R` (Eq. S35, L3135–3136). -/
noncomputable def cylHamDL0DR0 {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylSpace Lx →L[ℂ] cylSpace Lx :=
  ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
    ((g⁻¹ : ℂ) • (if i = 0 then cylAncX j else cylBarePlaquette (i, j)) +
      (g : ℂ) • (if i = 0 ∨ i = 1 then cylX (i, j) * cylAncZ j * cylAncZ (j - 1)
        else cylX (i, j)))

lemma cylHamDL0DR0_def {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylHamDL0DR0 (Lx := Lx) R g = ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • (if i = 0 then cylAncX j else cylBarePlaquette (i, j)) +
        (g : ℂ) • (if i = 0 ∨ i = 1 then cylX (i, j) * cylAncZ j * cylAncZ (j - 1)
          else cylX (i, j))) := by rfl

/-- Stage 1b intermediate cylinder defect Hamiltonian $H^{\mathcal{D}_R, 0;
\mathcal{D}_R, \bar 0}_c[g]$ on `lpWindow R` (Eq. S36, L3140–3142). -/
noncomputable def cylHamDR0DR0bar {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylSpace Lx →L[ℂ] cylSpace Lx :=
  ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
    ((g⁻¹ : ℂ) • (if i = 0 then cylAncX j * cylZ (0, j) * cylZ (0, j + 1)
        else cylBarePlaquette (i, j)) +
      (g : ℂ) • (if i = 1 then cylX (1, j) * cylAncZ j * cylAncZ (j - 1) else cylX (i, j)))

lemma cylHamDR0DR0bar_def {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylHamDR0DR0bar (Lx := Lx) R g = ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • (if i = 0 then cylAncX j * cylZ (0, j) * cylZ (0, j + 1)
          else cylBarePlaquette (i, j)) +
        (g : ℂ) • (if i = 1 then cylX (1, j) * cylAncZ j * cylAncZ (j - 1)
          else cylX (i, j))) := by rfl

/-- Stage 2 intermediate cylinder defect Hamiltonian $H^{\mathcal{D}_R, 0;
\mathcal{D}_R, 1}_c[g]$ on `lpWindow R` (Eq. S37, L3146–3148). -/
noncomputable def cylHamDR0DR1 {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylSpace Lx →L[ℂ] cylSpace Lx :=
  ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
    ((g⁻¹ : ℂ) • (if i = 0 then cylAncX j * cylZ (0, j) * cylZ (0, j + 1)
        else if i = 1 then cylX (1, j) else cylBarePlaquette (i, j)) +
      (g : ℂ) • (if i = 1 then lpPauliZProdOp {Sum.inr j, Sum.inr (j - 1),
            Sum.inl (1, j), Sum.inl (1, j - 1)}
        else if i = 2 then cylX (2, j) * lpPauliZProdOp {Sum.inl (1, j), Sum.inl (1, j - 1)}
        else cylX (i, j)))

lemma cylHamDR0DR1_def {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylHamDR0DR1 (Lx := Lx) R g = ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • (if i = 0 then cylAncX j * cylZ (0, j) * cylZ (0, j + 1)
          else if i = 1 then cylX (1, j) else cylBarePlaquette (i, j)) +
        (g : ℂ) • (if i = 1 then lpPauliZProdOp {Sum.inr j, Sum.inr (j - 1),
              Sum.inl (1, j), Sum.inl (1, j - 1)}
          else if i = 2 then cylX (2, j) * lpPauliZProdOp {Sum.inl (1, j), Sum.inl (1, j - 1)}
          else cylX (i, j))) := by rfl

/-- Stage 3 intermediate cylinder defect Hamiltonian $H^{\mathcal{D}_R, 0;
\mathcal{D}_R, L_x - 1}_c[g]$ on `lpWindow R` (Eq. S38, L3153–3155). -/
noncomputable def cylHamDR0DRLx1 {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylSpace Lx →L[ℂ] cylSpace Lx :=
  ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
    ((g⁻¹ : ℂ) • (if i = 0 then cylAncX j * cylZ (0, j) * cylZ (0, j + 1) else cylX (i, j)) +
      (g : ℂ) • (if i = 1 then lpPauliZProdOp {Sum.inr j, Sum.inr (j - 1),
            Sum.inl (1, j), Sum.inl (1, j - 1)}
        else if i = 0 then cylX (0, j) * lpPauliZProdOp {Sum.inl ((-1 : ZMod Lx), j),
            Sum.inl ((-1 : ZMod Lx), j - 1)}
        else cylBarePlaquette (i - 1, j - 1)))

lemma cylHamDR0DRLx1_def {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylHamDR0DRLx1 (Lx := Lx) R g = ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • (if i = 0 then cylAncX j * cylZ (0, j) * cylZ (0, j + 1) else cylX (i, j)) +
        (g : ℂ) • (if i = 1 then lpPauliZProdOp {Sum.inr j, Sum.inr (j - 1),
              Sum.inl (1, j), Sum.inl (1, j - 1)}
          else if i = 0 then cylX (0, j) * lpPauliZProdOp {Sum.inl ((-1 : ZMod Lx), j),
              Sum.inl ((-1 : ZMod Lx), j - 1)}
          else cylBarePlaquette (i - 1, j - 1))) := by rfl

/-- Stage 4 intermediate cylinder defect Hamiltonian $H^{\mathcal{D}_R, 1/2;
\mathcal{D}_R, L_x - 1}_c[g]$ on `lpWindow R` (L1595). -/
noncomputable def cylHamDRhalfDRLx1 {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylSpace Lx →L[ℂ] cylSpace Lx :=
  ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
    ((g⁻¹ : ℂ) • (if i = 0 then lpPauliZProdOp {Sum.inr j, Sum.inr (j - 1),
            Sum.inl (0, j), Sum.inl (0, j + 1)}
        else if i = 1 then cylX (1, j) * cylAncZ j * cylAncZ (j - 1) else cylX (i, j)) +
      (g : ℂ) • (if i = 1 then cylAncX (j - 1)
        else if i = 0 then cylX (0, j) * lpPauliZProdOp {Sum.inl ((-1 : ZMod Lx), j),
            Sum.inl ((-1 : ZMod Lx), j - 1)}
        else cylBarePlaquette (i - 1, j - 1)))

lemma cylHamDRhalfDRLx1_def {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylHamDRhalfDRLx1 (Lx := Lx) R g = ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • (if i = 0 then lpPauliZProdOp {Sum.inr j, Sum.inr (j - 1),
              Sum.inl (0, j), Sum.inl (0, j + 1)}
          else if i = 1 then cylX (1, j) * cylAncZ j * cylAncZ (j - 1) else cylX (i, j)) +
        (g : ℂ) • (if i = 1 then cylAncX (j - 1)
          else if i = 0 then cylX (0, j) * lpPauliZProdOp {Sum.inl ((-1 : ZMod Lx), j),
              Sum.inl ((-1 : ZMod Lx), j - 1)}
          else cylBarePlaquette (i - 1, j - 1))) := by rfl

/-- Stage 5 intermediate cylinder defect Hamiltonian $H^{\mathcal{D}_R, 0;
\mathcal{D}_R, 1/2}_c[g]$ on `lpWindow R` (L1597–1598; evaluated at `g⁻¹` gives
$H^{\mathcal{D}_R, 0; \mathcal{D}_R, 1/2}_c[g^{-1}]$, equal to `cylHamDR0DR0bar R g⁻¹`). -/
noncomputable def cylHamDR0DRhalf {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylSpace Lx →L[ℂ] cylSpace Lx :=
  cylHamDR0DR0bar R g

lemma cylHamDR0DRhalf_def {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylHamDR0DRhalf (Lx := Lx) R g = cylHamDR0DR0bar R g := by rfl

/-- Stage 1a conjugation (L1536, Eq. S35):
$\mathcal{U}'_s \tilde H_c[g] (\mathcal{U}'_s)^\dagger =
H^{\mathcal{D}_L,\bar 0;\mathcal{D}_R,\bar 0}_c[g]$. -/
theorem conjStarAlgAut_cylUStartPrime_cylLocalHam {Lx : ℕ} [NeZero Lx] (hLx : 3 ≤ Lx)
    {N R : ℕ} (hRN : R + 3 ≤ N) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStartPrime N)
        (cylLocalHam R g) =
      cylHamDL0DR0 R g := by
  rw [cylLocalHam_eq_sum hLx R g, cylHamDL0DR0_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mem_lpWindow] at hj
  rw [map_add, map_smul, map_smul,
    conjStarAlgAut_cylUStartPrime_cylExtPlaquette hLx i (by omega),
    conjStarAlgAut_cylUStartPrime_cylX hLx i (by omega)]

/-- Stage 1b conjugation (L1561, Eq. S36):
$\mathcal{U}_s \tilde H_c[g] \mathcal{U}_s^\dagger =
H^{\mathcal{D}_R,0;\mathcal{D}_R,\bar 0}_c[g]$. -/
theorem conjStarAlgAut_cylUStart_cylLocalHam {Lx : ℕ} [NeZero Lx] (hLx : 3 ≤ Lx)
    {N R : ℕ} (hRN : R + 3 ≤ N) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N) (cylLocalHam R g) =
      cylHamDR0DR0bar R g := by
  rw [cylLocalHam_eq_sum hLx R g, cylHamDR0DR0bar_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mem_lpWindow] at hj
  rw [map_add, map_smul, map_smul]
  refine congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)
  · by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte]
      exact conjStarAlgAut_cylUStart_cylExtPlaquette_zero hLx (by omega)
    · simp only [hi, ↓reduceIte,
        conjStarAlgAut_cylUStart_cylExtPlaquette_of_ne_zero hLx hi j]
  · by_cases hi : i = 1
    · subst hi
      simp only [↓reduceIte]
      exact conjStarAlgAut_cylUStart_cylX_one hLx (by omega)
    · simp only [hi, ↓reduceIte, conjStarAlgAut_cylUStart_cylX_of_ne_one hLx hi j]

/-- Flip conjugation connecting Stage 1a and Stage 1b (L1536):
$\mathcal{U}_{\mathrm{flip}} H^{\mathcal{D}_L,\bar 0;\mathcal{D}_R,\bar 0}_c[g]
\mathcal{U}_{\mathrm{flip}}^\dagger = H^{\mathcal{D}_R,0;\mathcal{D}_R,\bar 0}_c[g]$. -/
theorem conjStarAlgAut_cylUFlip_cylHamDL0DR0 {Lx : ℕ} [NeZero Lx] (hLx : 3 ≤ Lx)
    {N R : ℕ} (hRN : R + 3 ≤ N) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUFlip N) (cylHamDL0DR0 R g) =
      cylHamDR0DR0bar R g := by
  rw [← conjStarAlgAut_cylUStartPrime_cylLocalHam hLx hRN g, ← lpConj_mul,
    ← cylUStart_eq_flip_mul_startPrime, conjStarAlgAut_cylUStart_cylLocalHam hLx hRN g]

/-- Stage 2 conjugation (L1568, Eq. S37):
$\mathcal{U}_{\bar 0, 1} H^{\mathcal{D}_R,0;\mathcal{D}_R,\bar 0}_c[g]
\mathcal{U}_{\bar 0, 1}^\dagger = H^{\mathcal{D}_R,0;\mathcal{D}_R,1}_c[g]$. -/
theorem conjStarAlgAut_cylUMove1_cylHamDR0DR0bar {Lx : ℕ} [NeZero Lx] (hLx : 3 ≤ Lx)
    {N R : ℕ} (hRN : R + 3 ≤ N) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUMove N 1)
        (cylHamDR0DR0bar R g) =
      cylHamDR0DR1 R g := by
  rw [← conjStarAlgAut_cylUStart_cylLocalHam hLx hRN g, ← lpConj_mul,
    cylLocalHam_eq_sum hLx R g, cylHamDR0DR1_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mem_lpWindow] at hj
  rw [map_add, map_smul, map_smul,
    conjStarAlgAut_cylUMove1_cylUStart_cylExtPlaquette hLx i (by omega),
    conjStarAlgAut_cylUMove1_cylUStart_cylX hLx i (by omega)]

/-- Stage 3 conjugation (L1584–1587, Eq. S38):
$\mathcal{U}_{\mathrm{bulk}} H^{\mathcal{D}_R,0;\mathcal{D}_R,\bar 0}_c[g]
\mathcal{U}_{\mathrm{bulk}}^\dagger = H^{\mathcal{D}_R,0;\mathcal{D}_R,L_x-1}_c[g]$. -/
theorem conjStarAlgAut_cylUBulk_cylHamDR0DR0bar {Lx : ℕ} [NeZero Lx] (hLx : 3 ≤ Lx)
    {N R : ℕ} (hRN : R + 3 ≤ N) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUBulk N)
        (cylHamDR0DR0bar R g) =
      cylHamDR0DRLx1 R g := by
  rw [← conjStarAlgAut_cylUStart_cylLocalHam hLx hRN g, ← lpConj_mul,
    cylLocalHam_eq_sum hLx R g, cylHamDR0DRLx1_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mem_lpWindow] at hj
  rw [map_add, map_smul, map_smul,
    conjStarAlgAut_cylUBulk_cylUStart_cylExtPlaquette hLx i (by omega),
    conjStarAlgAut_cylUBulk_cylUStart_cylX hLx i (by omega)]

/-- Stage 4 conjugation (L1595):
$\mathcal{U}_{0,\bar 0} H^{\mathcal{D}_R,0;\mathcal{D}_R,L_x-1}_c[g]
\mathcal{U}_{0,\bar 0}^\dagger = H^{\mathcal{D}_R,1/2;\mathcal{D}_R,L_x-1}_c[g]$. -/
theorem conjStarAlgAut_cylUZeroBarZero_cylHamDR0DRLx1 {Lx : ℕ} [NeZero Lx] (hLx : 3 ≤ Lx)
    {N R : ℕ} (hRN : R + 3 ≤ N) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUZeroBarZero N)
        (cylHamDR0DRLx1 R g) =
      cylHamDRhalfDRLx1 R g := by
  rw [← conjStarAlgAut_cylUBulk_cylHamDR0DR0bar hLx hRN g,
    ← conjStarAlgAut_cylUStart_cylLocalHam hLx hRN g, ← lpConj_mul, ← lpConj_mul,
    mul_assoc (cylUZeroBarZero N), cylLocalHam_eq_sum hLx R g, cylHamDRhalfDRLx1_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mem_lpWindow] at hj
  rw [map_add, map_smul, map_smul,
    conjStarAlgAut_cylUZeroBarZero_bulk_cylExtPlaquette hLx i (by omega),
    conjStarAlgAut_cylUZeroBarZero_bulk_cylX hLx i (by omega)]

private lemma conjStarAlgAut_cylClose_term {Lx : ℕ} (hLx : 3 ≤ Lx)
    {N : ℕ} (i : ZMod Lx) {j : ℤ} (hj : j.natAbs + 3 ≤ N) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
        (((cylULxMinusOneZero N * cylUZeroBarZero N) * cylUBulk N) * cylUStart N)
        ((g⁻¹ : ℂ) • cylExtPlaquette (i, j) + (g : ℂ) • cylX (i, j)) =
      (g⁻¹ : ℂ) • Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
          (cylUStart N) (cylX (i, j)) +
        (g : ℂ) • Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
          (cylUStart N) (cylExtPlaquette (i - 1, j - 1)) := by
  have h1 := conjStarAlgAut_cylUClose_cylExtPlaquette hLx (N := N) i (j := j) hj
  have h2 := conjStarAlgAut_cylUClose_cylX hLx (N := N) i (j := j) hj
  rw [mul_assoc (cylULxMinusOneZero N * cylUZeroBarZero N), mul_assoc (cylULxMinusOneZero N),
    map_add, map_smul, map_smul, h1, h2]

private lemma conjStarAlgAut_cylClose_cylLocalHam {Lx : ℕ} [NeZero Lx] (hLx : 3 ≤ Lx)
    {N R : ℕ} (hRN : R + 3 ≤ N) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
        (((cylULxMinusOneZero N * cylUZeroBarZero N) * cylUBulk N) * cylUStart N)
        (cylLocalHam R g) =
      Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N)
        (Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylU N)
          (cylLocalHam R g)) := by
  have hlhs : Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
      (((cylULxMinusOneZero N * cylUZeroBarZero N) * cylUBulk N) * cylUStart N)
      (cylLocalHam R g) =
      ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
        ((g⁻¹ : ℂ) • Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
            (cylUStart N) (cylX (i, j)) +
          (g : ℂ) • Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
            (cylUStart N) (cylExtPlaquette (i - 1, j - 1))) := by
    rw [cylLocalHam_eq_sum hLx R g, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_lpWindow] at hj
    exact conjStarAlgAut_cylClose_term hLx i (by omega) g
  have hrhs : Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N)
      (Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylU N) (cylLocalHam R g)) =
      ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
        ((g⁻¹ : ℂ) • Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
            (cylUStart N) (cylX (i, j)) +
          (g : ℂ) • Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
            (cylUStart N) (cylExtPlaquette (i - 1, j - 1))) := by
    rw [conjStarAlgAut_cylU_cylLocalHam hLx hRN g, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_add, map_smul, map_smul]
  exact hlhs.trans hrhs.symm

/-- Stage 5 conjugation (L1597):
$\mathcal{U}_{L_x-1, 0} H^{\mathcal{D}_R,1/2;\mathcal{D}_R,L_x-1}_c[g]
\mathcal{U}_{L_x-1, 0}^\dagger$ equals $H^{\mathcal{D}_R,0;\mathcal{D}_R,1/2}_c[g^{-1}]$
up to the vertical-window truncation boundary terms at `-(R : ℤ) - 1` and `(R : ℤ)`. -/
theorem conjStarAlgAut_cylULxMinusOneZero_cylHamDRhalfDRLx1 {Lx : ℕ} [NeZero Lx] (hLx : 3 ≤ Lx)
    {N R : ℕ} (hRN : R + 4 ≤ N) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylULxMinusOneZero N)
        (cylHamDRhalfDRLx1 R g) =
      cylHamDR0DRhalf R g⁻¹ + (g : ℂ) • ∑ i : ZMod Lx,
        (Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N)
            (cylExtPlaquette (i, -(R : ℤ) - 1)) -
          Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N)
            (cylExtPlaquette (i, (R : ℤ)))) := by
  have hRN3 : R + 3 ≤ N := by omega
  have h1 : cylHamDRhalfDRLx1 (Lx := Lx) R g =
      Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
        (cylUZeroBarZero N * (cylUBulk N * cylUStart N)) (cylLocalHam R g) := by
    rw [lpConj_mul, lpConj_mul, conjStarAlgAut_cylUStart_cylLocalHam hLx hRN3 g,
      conjStarAlgAut_cylUBulk_cylHamDR0DR0bar hLx hRN3 g,
      conjStarAlgAut_cylUZeroBarZero_cylHamDR0DRLx1 hLx hRN3 g]
  calc
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylULxMinusOneZero N)
        (cylHamDRhalfDRLx1 R g)
        = Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
            (((cylULxMinusOneZero N * cylUZeroBarZero N) * cylUBulk N) * cylUStart N)
            (cylLocalHam R g) := by
          rw [h1, ← lpConj_mul]
          simp only [mul_assoc]
    _ = Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N)
          (Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylU N)
            (cylLocalHam R g)) :=
          conjStarAlgAut_cylClose_cylLocalHam hLx hRN3 g
    _ = Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N)
          (cylLocalHam R g⁻¹ + (g : ℂ) • ∑ i : ZMod Lx,
            (cylExtPlaquette (i, -(R : ℤ) - 1) - cylExtPlaquette (i, (R : ℤ)))) := by
          rw [conjStarAlgAut_cylU_cylLocalHam_shifted hLx hRN g]
    _ = cylHamDR0DRhalf R g⁻¹ + (g : ℂ) • ∑ i : ZMod Lx,
          (Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N)
              (cylExtPlaquette (i, -(R : ℤ) - 1)) -
            Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N)
              (cylExtPlaquette (i, (R : ℤ)))) := by
          rw [map_add, map_smul, map_sum, cylHamDR0DRhalf_def,
            conjStarAlgAut_cylUStart_cylLocalHam hLx hRN3 g⁻¹]
          refine congrArg (_ + (g : ℂ) • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          exact (Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (cylUStart N)).map_sub
            _ _

/-- Final closing step (L1598):
$(\mathcal{U}_s)^\dagger H^{\mathcal{D}_R,0;\mathcal{D}_R,1/2}_c[g^{-1}] \mathcal{U}_s =
\tilde H_c[g^{-1}]$. -/
theorem conjStarAlgAut_star_cylUStart_cylHamDR0DRhalf {Lx : ℕ} [NeZero Lx] (hLx : 3 ≤ Lx)
    {N R : ℕ} (hRN : R + 3 ≤ N) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (star (cylUStart N))
        (cylHamDR0DRhalf R g⁻¹) =
      cylLocalHam R g⁻¹ := by
  rw [cylHamDR0DRhalf_def, ← conjStarAlgAut_cylUStart_cylLocalHam hLx hRN g⁻¹, lpConj_star]

end IntermediateDefectHamiltonians

section CylinderDxDFusion

private lemma cylAncZ_comm {Lx : ℕ} (j₁ j₂ : ℤ) :
    Commute (cylAncZ (Lx := Lx) j₁) (cylAncZ (Lx := Lx) j₂) := by
  rw [Commute, SemiconjBy, cylAncZ_def, cylAncZ_def, lpPauliZOp_comm]

lemma cylAncProjFactor_comm {Lx : ℕ} (a : Finset ℤ) (j₁ j₂ : ℤ) :
    Commute ((1 / 2 : ℂ) • (1 + (if j₁ ∈ a then (-1 : ℂ) else 1) • cylAncZ (Lx := Lx) j₁))
      ((1 / 2 : ℂ) • (1 + (if j₂ ∈ a then (-1 : ℂ) else 1) • cylAncZ (Lx := Lx) j₂)) := by
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.add_left (Commute.one_left _) (Commute.add_right (Commute.one_right _) ?_)
  exact ((cylAncZ_comm j₁ j₂).smul_left _).smul_right _

/-- Finite-window ancilla twist-sector projector $\widehat P_a$ on `lpWindow R`, projecting
`cylAncZ j` to `-1` when `j ∈ a` and `+1` when `j ∉ a` (Eq. `eq:D-fusion`, L1176–1185). -/
noncomputable def cylAncSectorProj {Lx : ℕ} (R : ℕ) (a : Finset ℤ) :
    cylSpace Lx →L[ℂ] cylSpace Lx :=
  (lpWindow R).noncommProd
    (fun j ↦ (1 / 2 : ℂ) • (1 + (if j ∈ a then (-1 : ℂ) else 1) • cylAncZ j))
    (fun j₁ _ j₂ _ _ ↦ cylAncProjFactor_comm a j₁ j₂)

lemma cylAncSectorProj_def {Lx : ℕ} (R : ℕ) (a : Finset ℤ) :
    cylAncSectorProj (Lx := Lx) R a = (lpWindow R).noncommProd
      (fun j ↦ (1 / 2 : ℂ) • (1 + (if j ∈ a then (-1 : ℂ) else 1) • cylAncZ j))
      (fun j₁ _ j₂ _ _ ↦ cylAncProjFactor_comm a j₁ j₂) := by rfl

/-- Untwisted physical-sector projector $\widehat P_+ := \widehat P_{\emptyset}$ on `lpWindow R`
(Eq. `eq:D-fusion`, L1185). -/
noncomputable def cylAncPlusProj {Lx : ℕ} (R : ℕ) : cylSpace Lx →L[ℂ] cylSpace Lx :=
  cylAncSectorProj R ∅

lemma cylAncPlusProj_def {Lx : ℕ} (R : ℕ) :
    cylAncPlusProj (Lx := Lx) R = cylAncSectorProj R ∅ := by rfl

private lemma noncommProd_cylAncFactor_apply {Lx : ℕ} (S a : Finset ℤ)
    (hcomm : (↑S : Set ℤ).Pairwise (Function.onFun Commute
      (fun j ↦ (1 / 2 : ℂ) • (1 + (if j ∈ a then (-1 : ℂ) else 1) • cylAncZ (Lx := Lx) j))))
    (ψ : cylSpace Lx) (x : CylSite Lx → Bool) :
    ((S.noncommProd (fun j ↦ (1 / 2 : ℂ) • (1 + (if j ∈ a then (-1 : ℂ) else 1) •
        cylAncZ (Lx := Lx) j)) hcomm) ψ) x =
      (if ∀ j ∈ S, x (Sum.inr j) = decide (j ∈ a) then (1 : ℂ) else 0) * ψ x := by
  let g : ℤ → cylSpace Lx →L[ℂ] cylSpace Lx :=
    fun k ↦ (1 / 2 : ℂ) • (1 + (if k ∈ a then (-1 : ℂ) else 1) • cylAncZ (Lx := Lx) k)
  change ((S.noncommProd g hcomm) ψ) x = _
  induction S using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty]; simp
  | insert j S hj ih =>
      have hcomm' : (↑S : Set ℤ).Pairwise (Function.onFun Commute g) :=
        hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert j S))
      rw [Finset.noncommProd_insert_of_notMem S j g hcomm hj, mul_apply_eq_comp]
      change (g j ((S.noncommProd g hcomm') ψ)) x = _
      set w : cylSpace Lx := (S.noncommProd g hcomm') ψ
      have hw : w x = (if ∀ j ∈ S, x (Sum.inr j) = decide (j ∈ a) then (1 : ℂ) else 0) * ψ x :=
        ih hcomm'
      dsimp only [g]
      simp only [smul_apply, add_apply, one_apply_eq_self, lp.coeFn_smul, lp.coeFn_add,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, cylAncZ_def, lpPauliZOp_apply]
      by_cases hS : ∀ k ∈ S, x (Sum.inr k) = decide (k ∈ a)
      · have hw1 : w x = ψ x := by
          rw [hw, ite_eq_left_iff.mpr (fun hn ↦ absurd hS hn), one_mul]
        rw [hw1]
        by_cases hja : j ∈ a <;> by_cases hxj : x (Sum.inr j) = true
        · have hins : ∀ k ∈ insert j S, x (Sum.inr k) = decide (k ∈ a) := fun k hk ↦
            (Finset.mem_insert.mp hk).elim (fun hkj ↦ hkj ▸ by simp [hja, hxj]) (hS k)
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hins hn)]
          simp [hja, hxj]; ring
        · have hne : x (Sum.inr j) = false := Bool.eq_false_iff.mpr hxj
          have hins : ¬ ∀ k ∈ insert j S, x (Sum.inr k) = decide (k ∈ a) := fun h ↦ by
            have hk := h j (Finset.mem_insert_self j S)
            simp [hja, hne] at hk
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hins)]
          simp [hja, hne]
        · have hins : ¬ ∀ k ∈ insert j S, x (Sum.inr k) = decide (k ∈ a) := fun h ↦ by
            have hk := h j (Finset.mem_insert_self j S)
            simp [hja, hxj] at hk
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hins)]
          simp [hja, hxj]
        · have hne : x (Sum.inr j) = false := Bool.eq_false_iff.mpr hxj
          have hins : ∀ k ∈ insert j S, x (Sum.inr k) = decide (k ∈ a) := fun k hk ↦
            (Finset.mem_insert.mp hk).elim (fun hkj ↦ hkj ▸ by simp [hja, hne]) (hS k)
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hins hn)]
          simp [hja, hne]; ring
      · have hw0 : w x = 0 := by
          rw [hw, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hS), zero_mul]
        have hins : ¬ ∀ k ∈ insert j S, x (Sum.inr k) = decide (k ∈ a) := fun h ↦
          hS fun k hk ↦ h k (Finset.mem_insert_of_mem hk)
        rw [hw0, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hins)]; ring

@[simp, grind =]
lemma cylAncSectorProj_apply {Lx : ℕ} (R : ℕ) (a : Finset ℤ) (ψ : cylSpace Lx)
    (x : CylSite Lx → Bool) :
    (cylAncSectorProj (Lx := Lx) R a ψ) x =
      (if ∀ j ∈ lpWindow R, x (Sum.inr j) = decide (j ∈ a) then (1 : ℂ) else 0) * ψ x := by
  rw [cylAncSectorProj_def]
  exact noncommProd_cylAncFactor_apply (lpWindow R) a _ ψ x

@[simp, grind =]
lemma cylAncPlusProj_apply {Lx : ℕ} (R : ℕ) (ψ : cylSpace Lx) (x : CylSite Lx → Bool) :
    (cylAncPlusProj (Lx := Lx) R ψ) x =
      (if ∀ j ∈ lpWindow R, x (Sum.inr j) = false then (1 : ℂ) else 0) * ψ x := by
  rw [cylAncPlusProj_def, cylAncSectorProj_apply]
  have hf : ∀ j : ℤ, decide (j ∈ (∅ : Finset ℤ)) = false := fun j ↦
    decide_eq_false (Finset.notMem_empty j)
  by_cases h : ∀ j ∈ lpWindow R, x (Sum.inr j) = false
  · have h' : ∀ j ∈ lpWindow R, x (Sum.inr j) = decide (j ∈ (∅ : Finset ℤ)) := fun j hj ↦
      (h j hj).trans (hf j).symm
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  · have h' : ¬ ∀ j ∈ lpWindow R, x (Sum.inr j) = decide (j ∈ (∅ : Finset ℤ)) := fun hn ↦
      h fun j hj ↦ (hn j hj).trans (hf j)
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

private lemma star_cylAncProjFactor {Lx : ℕ} (a : Finset ℤ) (j : ℤ) :
    star ((1 / 2 : ℂ) • (1 + (if j ∈ a then (-1 : ℂ) else 1) • cylAncZ (Lx := Lx) j)) =
      (1 / 2 : ℂ) • (1 + (if j ∈ a then (-1 : ℂ) else 1) • cylAncZ (Lx := Lx) j) := by
  have hz : star (cylAncZ (Lx := Lx) j) = cylAncZ (Lx := Lx) j := by
    rw [cylAncZ_def, ← coe_lpPauliZUnitary, ← Unitary.coe_star, star_lpPauliZUnitary]
  rw [star_smul, star_add, star_one, star_smul, hz]
  have h1 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  have h2 : star (if j ∈ a then (-1 : ℂ) else 1) = if j ∈ a then (-1 : ℂ) else 1 := by
    split_ifs <;> norm_num
  rw [h1, h2]

private lemma star_noncommProd_selfAdjoint {α A : Type*} [Ring A] [StarRing A]
    (S : Finset α) (f : α → A) (hsa : ∀ j, star (f j) = f j)
    (hcomm : (↑S : Set α).Pairwise (Function.onFun Commute f)) :
    star (S.noncommProd f hcomm) = S.noncommProd f hcomm := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
      have hcomm' := hcomm.mono (Finset.subset_insert j S)
      have hc : Commute (f j) (S.noncommProd f hcomm') :=
        Finset.noncommProd_commute S f hcomm' (f j) fun k hk ↦
          hcomm (Finset.mem_insert_self j S) (Finset.mem_insert_of_mem hk) (fun h ↦ hj (h ▸ hk))
      rw [Finset.noncommProd_insert_of_notMem S j f hcomm hj, star_mul, hsa j, ih hcomm', hc.eq]

/-- Each twist-sector projector `cylAncSectorProj R a` is self-adjoint. -/
lemma star_cylAncSectorProj {Lx : ℕ} (R : ℕ) (a : Finset ℤ) :
    star (cylAncSectorProj (Lx := Lx) R a) = cylAncSectorProj R a := by
  rw [cylAncSectorProj_def]
  exact star_noncommProd_selfAdjoint (lpWindow R) _ (star_cylAncProjFactor a) _

/-- Product of two twist-sector projectors: orthogonal unless they agree on `lpWindow R`. -/
lemma cylAncSectorProj_mul_cylAncSectorProj {Lx : ℕ} (R : ℕ) (a b : Finset ℤ) :
    cylAncSectorProj (Lx := Lx) R a * cylAncSectorProj R b =
      if a ∩ lpWindow R = b ∩ lpWindow R then cylAncSectorProj R a else 0 := by
  ext ψ x
  by_cases hab : a ∩ lpWindow R = b ∩ lpWindow R
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h)]
    have hiff : (∀ j ∈ lpWindow R, x (Sum.inr j) = decide (j ∈ a)) ↔
        (∀ j ∈ lpWindow R, x (Sum.inr j) = decide (j ∈ b)) := by
      refine forall₂_congr fun j hj ↦ ?_
      have hmem : j ∈ a ↔ j ∈ b := by
        have := Finset.ext_iff.mp hab j
        simpa [Finset.mem_inter, hj] using this
      simp [hmem]
    simp only [mul_apply_eq_comp, cylAncSectorProj_apply]
    by_cases ha : ∀ j ∈ lpWindow R, x (Sum.inr j) = decide (j ∈ a)
    · have hb := hiff.mp ha
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hb h), one_mul]
    · have hb : ¬ ∀ j ∈ lpWindow R, x (Sum.inr j) = decide (j ∈ b) := fun h ↦ ha (hiff.mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hb), zero_mul, zero_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
    simp only [mul_apply_eq_comp, cylAncSectorProj_apply, zero_apply, lp.coeFn_zero, Pi.zero_apply]
    have hne : ¬ ((∀ j ∈ lpWindow R, x (Sum.inr j) = decide (j ∈ a)) ∧
        (∀ j ∈ lpWindow R, x (Sum.inr j) = decide (j ∈ b))) := by
      rintro ⟨ha, hb⟩; apply hab; ext j; simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hja, hj⟩
        have e1 := ha j hj; have e2 := hb j hj
        rw [decide_eq_true hja] at e1; exact ⟨decide_eq_true_eq.mp (e2.symm.trans e1), hj⟩
      · rintro ⟨hjb, hj⟩
        have e1 := ha j hj; have e2 := hb j hj
        rw [decide_eq_true hjb] at e2; exact ⟨decide_eq_true_eq.mp (e1.symm.trans e2), hj⟩
    by_cases ha : ∀ j ∈ lpWindow R, x (Sum.inr j) = decide (j ∈ a)
    · have hb : ¬ ∀ j ∈ lpWindow R, x (Sum.inr j) = decide (j ∈ b) := fun h ↦ hne ⟨ha, h⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb), zero_mul, mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), zero_mul]

@[simp]
lemma cylAncSectorProj_mul_self {Lx : ℕ} (R : ℕ) (a : Finset ℤ) :
    cylAncSectorProj (Lx := Lx) R a * cylAncSectorProj R a = cylAncSectorProj R a := by
  simp [cylAncSectorProj_mul_cylAncSectorProj]

lemma cylAncSectorProj_mul_of_ne {Lx : ℕ} (R : ℕ) {a b : Finset ℤ}
    (ha : a ∈ (lpWindow R).powerset) (hb : b ∈ (lpWindow R).powerset) (hne : a ≠ b) :
    cylAncSectorProj (Lx := Lx) R a * cylAncSectorProj R b = 0 := by
  rw [Finset.mem_powerset] at ha hb
  rw [cylAncSectorProj_mul_cylAncSectorProj, Finset.inter_eq_left.mpr ha,
    Finset.inter_eq_left.mpr hb, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

/-- Resolution of the identity across all finite-window ancilla twist sectors:
$\sum_{a \subseteq [-R, R]} \widehat P_a = 1$. -/
theorem sum_cylAncSectorProj {Lx : ℕ} (R : ℕ) :
    ∑ a ∈ (lpWindow R).powerset, cylAncSectorProj (Lx := Lx) R a = 1 := by
  ext ψ x
  simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply,
    cylAncSectorProj_apply, one_apply_eq_self]
  let a₀ : Finset ℤ := (lpWindow R).filter (fun j ↦ x (Sum.inr j) = true)
  have ha₀ : a₀ ∈ (lpWindow R).powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have ha₀_sat : ∀ j ∈ lpWindow R, x (Sum.inr j) = decide (j ∈ a₀) := fun j hj ↦ by
    cases hxj : x (Sum.inr j) <;> simp [a₀, hj, hxj]
  rw [Finset.sum_eq_single a₀]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha₀_sat h), one_mul]
  · intro b hb hne
    have hnot : ¬ ∀ j ∈ lpWindow R, x (Sum.inr j) = decide (j ∈ b) := fun h ↦ by
      apply hne; ext j; rw [Finset.mem_powerset] at hb
      simp only [a₀, Finset.mem_filter]; constructor
      · intro hjb; have hj := hb hjb
        exact ⟨hj, by rw [h j hj, decide_eq_true hjb]⟩
      · rintro ⟨hj, hxj⟩; have := h j hj; rw [hxj] at this; exact decide_eq_true_eq.mp this.symm
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul]
  · intro h; exact absurd ha₀ h

private lemma cylAncZ_mul_cylAncSectorProj {Lx : ℕ} (R : ℕ) (a : Finset ℤ) {j : ℤ}
    (hj : j ∈ lpWindow R) :
    cylAncZ (Lx := Lx) j * cylAncSectorProj R a =
      (if j ∈ a then (-1 : ℂ) else 1) • cylAncSectorProj R a := by
  ext ψ x
  simp only [mul_apply_eq_comp, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    cylAncZ_def, lpPauliZOp_apply, cylAncSectorProj_apply]
  split_ifs with hx hja
  · have hxj := hx j hj
    rw [decide_eq_true hja] at hxj
    simp [hxj]
  · have hxj := hx j hj
    rw [decide_eq_false hja] at hxj
    simp [hxj]
  · simp
  · simp

private lemma cylBarePlaquette_comm_cylAncZ {Lx : ℕ} (q : ZMod Lx × ℤ) (j : ℤ) :
    Commute (cylBarePlaquette (Lx := Lx) q) (cylAncZ j) := by
  rw [Commute, SemiconjBy, cylBarePlaquette_def, cylAncZ_def, ← lpPauliZProdOp_singleton,
    lpPauliZProdOp_comm]

private lemma cylX_comm_cylAncZ {Lx : ℕ} (q : ZMod Lx × ℤ) (j : ℤ) :
    Commute (cylX (Lx := Lx) q) (cylAncZ j) := by
  rw [Commute, SemiconjBy, cylX_def, cylAncZ_def, ← lpPauliXProdOp_singleton,
    ← lpPauliZProdOp_singleton, lpPauliXProdOp_mul_lpPauliZProdOp_comm]
  have hinter : ({Sum.inl q} : Finset (CylSite Lx)) ∩ {Sum.inr j} = ∅ := by ext s; simp
  rw [hinter, Finset.card_empty, pow_zero, one_smul]

private lemma cylBarePlaquette_comm_cylAncSectorProj {Lx : ℕ} (R : ℕ) (a : Finset ℤ)
    (q : ZMod Lx × ℤ) :
    Commute (cylBarePlaquette (Lx := Lx) q) (cylAncSectorProj R a) := by
  rw [cylAncSectorProj_def]
  exact Finset.noncommProd_commute _ _ _ _ fun j _ ↦
    ((Commute.one_right _).add_right
      ((cylBarePlaquette_comm_cylAncZ q j).smul_right _)).smul_right _

private lemma cylX_comm_cylAncSectorProj {Lx : ℕ} (R : ℕ) (a : Finset ℤ) (q : ZMod Lx × ℤ) :
    Commute (cylX (Lx := Lx) q) (cylAncSectorProj R a) := by
  rw [cylAncSectorProj_def]
  exact Finset.noncommProd_commute _ _ _ _ fun j _ ↦
    ((Commute.one_right _).add_right
      ((cylX_comm_cylAncZ q j).smul_right _)).smul_right _

/-- Bare untwisted physical cylinder Hamiltonian $H_c[g]$ on `lpWindow R`. -/
noncomputable def cylBareLocalHam {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylSpace Lx →L[ℂ] cylSpace Lx :=
  ∑ i : ZMod Lx, ∑ j ∈ lpWindow R, ((g⁻¹ : ℂ) • cylBarePlaquette (i, j) + (g : ℂ) • cylX (i, j))

lemma cylBareLocalHam_def {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylBareLocalHam (Lx := Lx) R g = ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
      ((g⁻¹ : ℂ) • cylBarePlaquette (i, j) + (g : ℂ) • cylX (i, j)) := by rfl

/-- Sector-$a$ twisted cylinder Hamiltonian $H_a[g]$ (`L1177`), flipping boundary plaquettes
`(0, j)` precisely for `j ∈ a`. -/
noncomputable def cylTwistedHam {Lx : ℕ} [NeZero Lx] (R : ℕ) (a : Finset ℤ) (g : ℝ) :
    cylSpace Lx →L[ℂ] cylSpace Lx :=
  ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
    (((if i = 0 ∧ j ∈ a then (-1 : ℂ) else 1) * (g⁻¹ : ℂ)) • cylBarePlaquette (i, j) +
      (g : ℂ) • cylX (i, j))

lemma cylTwistedHam_def {Lx : ℕ} [NeZero Lx] (R : ℕ) (a : Finset ℤ) (g : ℝ) :
    cylTwistedHam (Lx := Lx) R a g = ∑ i : ZMod Lx, ∑ j ∈ lpWindow R,
      (((if i = 0 ∧ j ∈ a then (-1 : ℂ) else 1) * (g⁻¹ : ℂ)) • cylBarePlaquette (i, j) +
        (g : ℂ) • cylX (i, j)) := by rfl

@[simp]
lemma cylTwistedHam_empty {Lx : ℕ} [NeZero Lx] (R : ℕ) (g : ℝ) :
    cylTwistedHam (Lx := Lx) R ∅ g = cylBareLocalHam R g := by
  simp [cylTwistedHam_def, cylBareLocalHam_def]

lemma cylTwistedHam_comm_cylAncSectorProj {Lx : ℕ} [NeZero Lx] (R : ℕ) (a b : Finset ℤ)
    (g : ℝ) :
    Commute (cylTwistedHam (Lx := Lx) R a g) (cylAncSectorProj R b) := by
  rw [cylTwistedHam_def]
  refine Commute.sum_left Finset.univ _ _ fun i _ ↦ ?_
  refine Commute.sum_left (lpWindow R) _ _ fun j _ ↦ ?_
  exact ((cylBarePlaquette_comm_cylAncSectorProj R b (i, j)).smul_left _).add_left
    ((cylX_comm_cylAncSectorProj R b (i, j)).smul_left _)

lemma cylLocalHam_mul_cylAncSectorProj {Lx : ℕ} [NeZero Lx] (hLx : 3 ≤ Lx) (R : ℕ)
    (a : Finset ℤ) (g : ℝ) :
    cylLocalHam (Lx := Lx) R g * cylAncSectorProj R a =
      cylTwistedHam R a g * cylAncSectorProj R a := by
  rw [cylLocalHam_eq_sum hLx R g, cylTwistedHam_def, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [add_mul, smul_mul_assoc]
  congr 1; rw [cylExtPlaquette_def]; by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte, true_and, mul_assoc, cylAncZ_mul_cylAncSectorProj R a hj]
    rw [mul_smul_comm, smul_smul]; congr 1; ring
  · simp [hi]

/-- Block-diagonalization of the extended cylinder Hamiltonian $\tilde H_c[g]$ across the $2^{2R+1}$
twist sectors on `lpWindow R`. -/
theorem cylLocalHam_eq_sum_twistedHam {Lx : ℕ} [NeZero Lx] (hLx : 3 ≤ Lx) (R : ℕ) (g : ℝ) :
    cylLocalHam (Lx := Lx) R g =
      ∑ a ∈ (lpWindow R).powerset, cylTwistedHam R a g * cylAncSectorProj R a := by
  conv_lhs => rw [← mul_one (cylLocalHam (Lx := Lx) R g), ← sum_cylAncSectorProj (Lx := Lx) R]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ cylLocalHam_mul_cylAncSectorProj hLx R a g

/-- **Cylinder $\mathcal{D} \times \mathcal{D}$ Fusion Rule** (Eqs. `eq:DxD_fusion` & `eq:D-fusion`,
L1165–1185, L1563): conjugating the two-defect Hamiltonian $H_{\mathcal{D};\mathcal{D}} =
H^{\mathcal{D}_R,0;\mathcal{D}_R,\bar 0}_c[g]$ by $\lambda := \mathcal{U}_s^\dagger$ decomposes
it into the direct sum over twist sectors $H_a[g] \otimes \widehat P_a$. -/
theorem conjStarAlgAut_star_cylUStart_cylHamDR0DR0bar_eq_sum_twistedHam {Lx : ℕ} [NeZero Lx]
    (hLx : 3 ≤ Lx) {N R : ℕ} (hRN : R + 3 ≤ N) (g : ℝ) :
    Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx) (star (cylUStart N))
        (cylHamDR0DR0bar R g) =
      ∑ a ∈ (lpWindow R).powerset, cylTwistedHam R a g * cylAncSectorProj R a := by
  rw [← conjStarAlgAut_cylUStart_cylLocalHam hLx hRN g, lpConj_star]
  exact cylLocalHam_eq_sum_twistedHam hLx R g

/-- Untwisted physical-sector projection of the $\mathcal{D} \times \mathcal{D}$ fusion identity
(L1185): $\widehat P_+ \left(\mathcal{U}_s^\dagger H_{\mathcal{D};\mathcal{D}}
\mathcal{U}_s\right) \widehat P_+ = H_c[g] \widehat P_+$. -/
theorem cylAncPlusProj_conj_cylHamDR0DR0bar {Lx : ℕ} [NeZero Lx] (hLx : 3 ≤ Lx)
    {N R : ℕ} (hRN : R + 3 ≤ N) (g : ℝ) :
    cylAncPlusProj R * (Unitary.conjStarAlgAut ℂ (cylSpace Lx →L[ℂ] cylSpace Lx)
        (star (cylUStart N)) (cylHamDR0DR0bar R g)) * cylAncPlusProj R =
      cylBareLocalHam R g * cylAncPlusProj R := by
  have hcomm : Commute (cylBareLocalHam (Lx := Lx) R g) (cylAncSectorProj R ∅) := by
    simpa [cylTwistedHam_empty] using cylTwistedHam_comm_cylAncSectorProj (Lx := Lx) R ∅ ∅ g
  rw [conjStarAlgAut_star_cylUStart_cylHamDR0DR0bar_eq_sum_twistedHam hLx hRN g,
    ← cylLocalHam_eq_sum_twistedHam hLx R g, cylAncPlusProj_def, mul_assoc,
    cylLocalHam_mul_cylAncSectorProj hLx R ∅ g, cylTwistedHam_empty,
    hcomm.eq, ← mul_assoc, cylAncSectorProj_mul_self, ← hcomm.eq]

end CylinderDxDFusion

end Papers.arxiv_2512_21436
