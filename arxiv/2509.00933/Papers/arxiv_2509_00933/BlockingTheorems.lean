module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassima Ait Sadi, Rezki Chemlal,
   "Irrational eigenvalues of D-Dimensional Cellular automata", arXiv:2509.00933,
   https://arxiv.org/abs/2509.00933. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00933.TopologyDynamics

/-!
# Blocking Patterns, Kůrka's Classification, Burkhead's Theorem, and Protective Collars

This module proves Kůrka's 1D classification theorem (dimension `1`), Burkhead's higher-dimensional
blocking theorem (arbitrary dimension `d`), and the disjoint-block protective collar theorem used
in the ergodic blocking results of `arXiv:2509.00933`.

## Main declarations

* `Papers.arxiv_2509_00933.isAlmostEquicontinuousCA_of_isEquicontinuousCA`,
  `Papers.arxiv_2509_00933.not_isSensitiveCA_of_equicontinuityPts_nonempty`,
  `Papers.arxiv_2509_00933.not_isSensitiveCA_of_isAlmostEquicontinuousCA`,
  `Papers.arxiv_2509_00933.exists_blockingPattern_of_not_isSensitiveCA`.
* `Papers.arxiv_2509_00933.isEquicontinuousCA_caOfLocalRule_zero`,
  `Papers.arxiv_2509_00933.isAlmostEquicontinuousCA_of_exists_blockingPattern_one`,
  `Papers.arxiv_2509_00933.kurka_tfae`: Kůrka's 1D equivalence.
* `Papers.arxiv_2509_00933.isAlmostEquicontinuousCA_of_exists_fullyBlockingPattern`:
  Burkhead's higher-dimensional blocking theorem.
* `Papers.arxiv_2509_00933.blockingShellCylinder`,
  `Papers.arxiv_2509_00933.eventuallyPeriodic_trace_of_mem_blockingShellCylinder`:
  disjoint-block protective collar construction ensuring eventually periodic central traces.

## Source correspondence

Corresponds to Theorem 5 (lines 202--210, Kůrka) and Theorem 6 (lines 216--218, Burkhead) in
Section 2.1, together with the protective collar geometry of Proposition 19 (lines 585--613) in
Section 3.2 (`Some_spectrale_properties_of_D_dimensional_CA.tex`, `arXiv:2509.00933`).

## Formalization Notes

None in this module. (The disjoint-block tiling collar used here corrects the overlapping shell
`τ(w, n)` in the proof of Proposition 19, lines 593--600, which can be empty for non-constant
patterns of size greater than `1`.)
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2509_00933

section GeneralBlocking

variable {d : ℕ} {A : Type*}

/-- Every equicontinuous cellular automaton is almost equicontinuous. -/
theorem isAlmostEquicontinuousCA_of_isEquicontinuousCA [TopologicalSpace A] [DiscreteTopology A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsEquicontinuousCA F) :
    IsAlmostEquicontinuousCA F := by
  rw [isAlmostEquicontinuousCA_iff]
  refine ⟨Set.univ, fun x _ ↦ hF x, IsGδ.univ, dense_univ⟩

/-- If `F` admits an equicontinuity point, then `F` is not sensitive to initial conditions. -/
theorem not_isSensitiveCA_of_equicontinuityPts_nonempty [TopologicalSpace A] [DiscreteTopology A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hne : (equicontinuityPts F).Nonempty) :
    ¬ IsSensitiveCA F := by
  obtain ⟨x, hx⟩ := hne
  intro ⟨ε, hε, hsens⟩
  obtain ⟨δ, hδ, hball⟩ := mem_equicontinuityPts_iff.mp hx ε hε
  obtain ⟨y, hyδ, n, hyn⟩ := hsens x δ hδ
  exact not_lt_of_ge hyn (hball y hyδ n)

/-- Implication `(3) → (1)` in all dimensions: every almost equicontinuous cellular automaton over
a nonempty discrete alphabet is not sensitive. -/
theorem not_isSensitiveCA_of_isAlmostEquicontinuousCA [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A]
    {F : ((Fin d → ℤ) → A) → ((Fin d → ℤ) → A)} (hF : IsAlmostEquicontinuousCA F) :
    ¬ IsSensitiveCA F := by
  have hd : Dense (equicontinuityPts F) := dense_of_mem_residual hF
  exact not_isSensitiveCA_of_equicontinuityPts_nonempty hd.nonempty

/-- Implication `(1) → (2)` in all dimensions: if `F = caOfLocalRule r f` is not sensitive to
initial conditions, then `F` admits an `(r,...,r)`-blocking pattern. -/
theorem exists_blockingPattern_of_not_isSensitiveCA [TopologicalSpace A] [DiscreteTopology A]
    {r : ℕ} {f : (symBox d r → A) → A}
    (hns : ¬ IsSensitiveCA (caOfLocalRule r f)) :
    ∃ (k : ℕ) (p : ℕ) (w : rectBox (fun _ : Fin d ↦ k) → A),
      IsBlockingPattern (caOfLocalRule r f) (fun _ ↦ k) (fun _ ↦ r) (fun _ ↦ p) w := by
  let F := caOfLocalRule r f
  have hca : IsCellularAutomaton F := isCellularAutomaton_caOfLocalRule r f
  simp only [isSensitiveCA_def, not_exists, not_and, not_forall] at hns
  have hpt := hns ((2 : ℝ)⁻¹ ^ r) (pow_pos (by norm_num) r)
  push Not at hpt
  obtain ⟨x, δ, hδ, hball⟩ := hpt
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  let N : ℕ := max M r
  have hN_pow : (2 : ℝ)⁻¹ ^ N < δ := by
    refine lt_of_le_of_lt ?_ hM
    exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mpr (le_max_left M r)
  let k : ℕ := 2 * N + 1
  let off : Fin d → ℤ := fun _ ↦ (N : ℤ)
  let w : rectBox (fun _ : Fin d ↦ k) → A := fun j ↦ x (j.1 - off)
  refine ⟨k, N, w, fun _ ↦ ?_, fun y₁ hy₁ y₂ hy₂ n j hj ↦ ?_⟩
  · dsimp [k, N]; omega
  · have hdist_x : ∀ y ∈ patternCylinder w 0,
        caDist x (SymbolicDynamics.FullShift.shift off y) < δ := by
      intro y hy
      refine lt_trans (caDist_lt_inv_two_pow_iff.mpr fun v hv ↦ ?_) hN_pow
      have hbox : v + off ∈ rectBox (fun _ : Fin d ↦ k) := by
        rw [mem_rectBox_iff]
        intro s
        have hvs := (latticeNorm_le_iff.mp hv) s
        dsimp [off, k]
        omega
      have hy0 := hy ⟨v + off, hbox⟩
      rw [zero_add] at hy0
      rw [SymbolicDynamics.FullShift.shift_apply, add_comm off v, hy0]
      dsimp [w]
      simp only [add_sub_cancel_right]
    have hy₁' := caDist_lt_inv_two_pow_iff.mp (hball _ (hdist_x y₁ hy₁) n)
    have hy₂' := caDist_lt_inv_two_pow_iff.mp (hball _ (hdist_x y₂ hy₂) n)
    have hj_sub : latticeNorm (j - off) ≤ r := by
      rw [latticeNorm_le_iff]
      intro s
      have hjs := (mem_offsetBox_iff.mp hj) s
      dsimp [off] at hjs ⊢
      omega
    have heq₁ := hy₁' (j - off) hj_sub
    have heq₂ := hy₂' (j - off) hj_sub
    rw [hca.shift_iterate n off y₁, SymbolicDynamics.FullShift.shift_apply] at heq₁
    rw [hca.shift_iterate n off y₂, SymbolicDynamics.FullShift.shift_apply] at heq₂
    have hadd : off + (j - off) = j := add_sub_cancel _ _
    rw [hadd] at heq₁ heq₂
    exact heq₁.symm.trans heq₂

/-- A radius-`0` cellular automaton `caOfLocalRule 0 f` is non-expansive under `caDist`, hence
equicontinuous (and almost equicontinuous). -/
theorem isEquicontinuousCA_caOfLocalRule_zero [TopologicalSpace A] [DiscreteTopology A]
    (f : (symBox d 0 → A) → A) :
    IsEquicontinuousCA (caOfLocalRule 0 f) := by
  have hpoint : ∀ (n : ℕ) (x y : (Fin d → ℤ) → A) (i : Fin d → ℤ),
      x i = y i → (caOfLocalRule 0 f)^[n] x i = (caOfLocalRule 0 f)^[n] y i := by
    intro n x y i hxy
    induction n with
    | zero => exact hxy
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', caOfLocalRule_apply,
        caOfLocalRule_apply]
      congr 1
      funext u
      have hu0 : u.1 = 0 := latticeNorm_eq_zero_iff.mp (Nat.le_zero.mp (mem_symBox_iff.mp u.2))
      simpa only [hu0, add_zero] using ih
  have hdist : ∀ (n : ℕ) (x y : (Fin d → ℤ) → A),
      caDist ((caOfLocalRule 0 f)^[n] x) ((caOfLocalRule 0 f)^[n] y) ≤ caDist x y := by
    intro n x y
    classical
    rw [caDist_def, caDist_def]
    split_ifs with hfn hxy hxy
    · exact le_rfl
    · exact pow_nonneg (by norm_num) _
    · exact absurd (congrArg (fun z ↦ (caOfLocalRule 0 f)^[n] z) hxy) hfn
    · refine (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mpr ?_
      obtain ⟨j, hj_norm, hj_ne⟩ := Nat.find_spec (exists_latticeNorm_ne hfn)
      exact Nat.find_min' (exists_latticeNorm_ne hxy)
        ⟨j, hj_norm, fun heq ↦ hj_ne (hpoint n x y j heq)⟩
  rw [isEquicontinuousCA_iff]
  intro x
  rw [mem_equicontinuityPts_iff]
  intro ε hε
  exact ⟨ε, hε, fun y hy n ↦ lt_of_le_of_lt (hdist n x y) hy⟩

end GeneralBlocking

section KurkaOneDim

variable {A : Type*}

/-- In dimension `1`, if a cellular automaton `caOfLocalRule r f` over a finite discrete alphabet
admits an `r`-blocking word, then it is almost equicontinuous. -/
theorem isAlmostEquicontinuousCA_of_exists_blockingPattern_one [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {r : ℕ} {f : (symBox 1 r → A) → A}
    (hblk : ∃ (k p : ℕ) (w : rectBox (fun _ : Fin 1 ↦ k) → A),
      IsBlockingPattern (caOfLocalRule r f) (fun _ ↦ k) (fun _ ↦ r) (fun _ ↦ p) w) :
    IsAlmostEquicontinuousCA (caOfLocalRule r f) := by
  by_cases hA : IsEmpty A
  · rw [isAlmostEquicontinuousCA_iff]
    refine ⟨Set.univ, fun x _ ↦ isEmptyElim (x 0), IsGδ.univ, dense_univ⟩
  rw [not_isEmpty_iff] at hA
  rcases eq_or_ne r 0 with rfl | hr_pos
  · exact isAlmostEquicontinuousCA_of_isEquicontinuousCA (isEquicontinuousCA_caOfLocalRule_zero f)
  obtain ⟨k, p, w, hw⟩ := hblk
  let F := caOfLocalRule r f
  have hca : IsCellularAutomaton F := isCellularAutomaton_caOfLocalRule r f
  let pt : ℤ → (Fin 1 → ℤ) := fun z _ ↦ z
  let U : ℕ → Set ((Fin 1 → ℤ) → A) := fun m ↦
    (⋃ a : ℕ, patternCylinder w (pt (-((m + k + a : ℕ) : ℤ)))) ∩
      (⋃ b : ℕ, patternCylinder w (pt ((m + 1 + b : ℕ) : ℤ)))
  have hU_open : ∀ m : ℕ, IsOpen (U m) := fun m ↦
    (isOpen_iUnion fun a ↦ isOpen_patternCylinder w _).inter
      (isOpen_iUnion fun b ↦ isOpen_patternCylinder w _)
  have hU_dense : ∀ m : ℕ, Dense (U m) := by
    intro m
    rw [dense_iff_inter_open]
    intro V hV hVne
    obtain ⟨x₀, hx₀V⟩ := hVne
    obtain ⟨J, u, hu, hpi⟩ := isOpen_pi_iff.mp hV x₀ hx₀V
    let M : ℕ := max m (J.sup latticeNorm) + 1
    let iL : ℤ := -((M + k : ℕ) : ℤ)
    let iR : ℤ := ((M + 1 : ℕ) : ℤ)
    let y : (Fin 1 → ℤ) → A := fun v ↦
      if hL : v - pt iL ∈ rectBox (fun _ ↦ k) then w ⟨v - pt iL, hL⟩
      else if hR : v - pt iR ∈ rectBox (fun _ ↦ k) then w ⟨v - pt iR, hR⟩
      else x₀ v
    have hL_not_J : ∀ v ∈ J, v - pt iL ∉ rectBox (fun _ ↦ k) := by
      intro v hv hmem
      have hle := (latticeNorm_le_iff.mp (Finset.le_sup hv)) 0
      have hrb := (mem_rectBox_iff.mp hmem) 0
      have hmM : J.sup latticeNorm < M := by dsimp [M]; omega
      dsimp [pt, iL] at hrb
      omega
    have hR_not_J : ∀ v ∈ J, v - pt iR ∉ rectBox (fun _ ↦ k) := by
      intro v hv hmem
      have hle := (latticeNorm_le_iff.mp (Finset.le_sup hv)) 0
      have hrb := (mem_rectBox_iff.mp hmem) 0
      have hmM : J.sup latticeNorm < M := by dsimp [M]; omega
      dsimp [pt, iR] at hrb
      omega
    have hLR_disj : ∀ v, v - pt iR ∈ rectBox (fun _ ↦ k) →
        v - pt iL ∉ rectBox (fun _ ↦ k) := by
      intro v hR hL
      have hR0 := (mem_rectBox_iff.mp hR) 0
      have hL0 := (mem_rectBox_iff.mp hL) 0
      dsimp [pt, iL, iR] at hR0 hL0
      omega
    have hyV : y ∈ V := by
      refine hpi fun v hv ↦ ?_
      have hy_eq : y v = x₀ v := by
        dsimp [y]
        simp only [hL_not_J v hv, hR_not_J v hv, ↓reduceDIte]
      rw [hy_eq]
      exact (hu v hv).2
    have hyL : y ∈ patternCylinder w (pt iL) := by
      intro ⟨j, hj⟩
      dsimp [y]
      have hj' : pt iL + j - pt iL ∈ rectBox (fun _ ↦ k) := by
        simpa only [add_sub_cancel_left] using hj
      simp only [hj', ↓reduceDIte]
      congr 1; ext s; simp [add_sub_cancel_left]
    have hyR : y ∈ patternCylinder w (pt iR) := by
      intro ⟨j, hj⟩
      dsimp [y]
      have hj' : pt iR + j - pt iR ∈ rectBox (fun _ ↦ k) := by
        simpa only [add_sub_cancel_left] using hj
      simp only [hLR_disj _ hj', hj', ↓reduceDIte]
      congr 1; ext s; simp [add_sub_cancel_left]
    have hm_le : m ≤ M := by dsimp [M]; omega
    let a : ℕ := M - m
    have ha : M = m + a := by dsimp [a]; omega
    have haL : -((M + k : ℕ) : ℤ) = -((m + k + a : ℕ) : ℤ) := by omega
    have hbR : ((M + 1 : ℕ) : ℤ) = ((m + 1 + a : ℕ) : ℤ) := by omega
    refine ⟨y, hyV, ⟨Set.mem_iUnion.mpr ⟨a, ?_⟩, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩⟩
    · simpa only [iL, ← haL] using hyL
    · simpa only [iR, ← hbR] using hyR
  have hBaire : BaireSpace ((Fin 1 → ℤ) → A) := baireSpace_config
  have h_inter_dense : Dense (⋂ m : ℕ, U m) := BaireSpace.baire_property U hU_open hU_dense
  have h_inter_gdelta : IsGδ (⋂ m : ℕ, U m) := IsGδ.iInter_of_isOpen hU_open
  rw [isAlmostEquicontinuousCA_iff]
  refine ⟨⋂ m : ℕ, U m, fun x hx ↦ ?_, h_inter_gdelta, h_inter_dense⟩
  rw [mem_equicontinuityPts_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨a, hxL⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx N).1
  obtain ⟨b, hxR⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx N).2
  let iL : ℤ := -((N + k + a : ℕ) : ℤ)
  let iR : ℤ := ((N + 1 + b : ℕ) : ℤ)
  let M : ℕ := max (N + k + a) (N + 1 + b + k)
  refine ⟨(2 : ℝ)⁻¹ ^ M, pow_pos (by norm_num) M, fun y hy n ↦ ?_⟩
  refine lt_trans (caDist_lt_inv_two_pow_iff.mpr fun v hv ↦ ?_) hN
  have hxy_box : ∀ j : Fin 1 → ℤ, latticeNorm j ≤ M → x j = y j :=
    caDist_lt_inv_two_pow_iff.mp hy
  have hyL : y ∈ patternCylinder w (pt iL) := by
    intro ⟨j, hj⟩
    rw [← hxL ⟨j, hj⟩]
    refine (hxy_box (pt iL + j) ?_).symm
    rw [latticeNorm_le_iff]
    intro s
    have h0 : s = 0 := Subsingleton.elim s 0
    subst h0
    have hjs := (mem_rectBox_iff.mp hj) 0
    dsimp [pt, iL, M]
    omega
  have hyR : y ∈ patternCylinder w (pt iR) := by
    intro ⟨j, hj⟩
    rw [← hxR ⟨j, hj⟩]
    refine (hxy_box (pt iR + j) ?_).symm
    rw [latticeNorm_le_iff]
    intro s
    have h0 : s = 0 := Subsingleton.elim s 0
    subst h0
    have hjs := (mem_rectBox_iff.mp hj) 0
    dsimp [pt, iR, M]
    omega
  let I : Set (Fin 1 → ℤ) := {m | iL + (p : ℤ) + (r : ℤ) ≤ m 0 ∧ m 0 < iR + (p : ℤ)}
  let W : Set (Fin 1 → ℤ) :=
    {m | (iL + (p : ℤ) ≤ m 0 ∧ m 0 < iL + (p : ℤ) + (r : ℤ)) ∨
      (iR + (p : ℤ) ≤ m 0 ∧ m 0 < iR + (p : ℤ) + (r : ℤ))}
  have hstep : ∀ m ∈ I, ∀ u ∈ symBox 1 r, m + u ∈ I ∪ W := by
    intro m hm u hu
    have hu0 := (latticeNorm_le_iff.mp (mem_symBox_iff.mp hu)) 0
    have hm0 : iL + (p : ℤ) + (r : ℤ) ≤ m 0 ∧ m 0 < iR + (p : ℤ) := hm
    have hmu : (m + u) 0 = m 0 + u 0 := rfl
    by_cases h1 : m 0 + u 0 < iL + (p : ℤ) + (r : ℤ)
    · right; left; exact ⟨by omega, hmu.symm ▸ h1⟩
    · by_cases h2 : iR + (p : ℤ) ≤ m 0 + u 0
      · right; right; exact ⟨hmu.symm ▸ h2, by omega⟩
      · left; exact ⟨by omega, by omega⟩
  have hI_eq : ∀ m ∈ I, x m = y m := by
    intro m hm
    refine hxy_box m ?_
    rw [latticeNorm_le_iff]
    intro s
    have h0 : s = 0 := Subsingleton.elim s 0
    subst h0
    have hk_pr : (p : ℤ) + r ≤ k := Int.ofNat_le.mpr (hw.1 0)
    dsimp [I, iL, iR, M] at hm ⊢
    omega
  have hW_eq : ∀ t : ℕ, ∀ z ∈ W, F^[t] x z = F^[t] y z := by
    intro t z hz
    rcases hz with ⟨hzL, hzR⟩ | ⟨hzL, hzR⟩
    · have hsub : z - pt iL ∈ offsetBox (fun _ : Fin 1 ↦ p) (fun _ : Fin 1 ↦ r) := by
        rw [mem_offsetBox_iff]
        intro s
        have h0 : s = 0 := Subsingleton.elim s 0
        subst h0
        dsimp [pt]
        omega
      have heq := IsBlockingPattern.eq_on_translate hca.2 hw (pt iL) hxL hyL t hsub
      simpa only [add_sub_cancel] using heq
    · have hsub : z - pt iR ∈ offsetBox (fun _ : Fin 1 ↦ p) (fun _ : Fin 1 ↦ r) := by
        rw [mem_offsetBox_iff]
        intro s
        have h0 : s = 0 := Subsingleton.elim s 0
        subst h0
        dsimp [pt]
        omega
      have heq := IsBlockingPattern.eq_on_translate hca.2 hw (pt iR) hxR hyR t hsub
      simpa only [add_sub_cancel] using heq
  have hvI : v ∈ I := by
    have hv0 := (latticeNorm_le_iff.mp hv) 0
    have hk_pr : (p : ℤ) + r ≤ k := Int.ofNat_le.mpr (hw.1 0)
    dsimp [I, iL, iR]
    omega
  exact caOfLocalRule_iterate_eq_of_wall hstep hI_eq hW_eq n hvI

/-- **Kůrka's Theorem 1**: For a 1D cellular automaton `caOfLocalRule r f` over a finite nonempty
discrete alphabet, non-sensitivity, existence of an `r`-blocking word, and almost equicontinuity
are equivalent. -/
theorem kurka_tfae [Finite A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    {r : ℕ} (f : (symBox 1 r → A) → A) :
    List.TFAE
      [¬ IsSensitiveCA (caOfLocalRule r f),
       ∃ (k p : ℕ) (w : rectBox (fun _ : Fin 1 ↦ k) → A),
         IsBlockingPattern (caOfLocalRule r f) (fun _ ↦ k) (fun _ ↦ r) (fun _ ↦ p) w,
       IsAlmostEquicontinuousCA (caOfLocalRule r f)] := by
  tfae_have 1 → 2 := exists_blockingPattern_of_not_isSensitiveCA
  tfae_have 2 → 3 := isAlmostEquicontinuousCA_of_exists_blockingPattern_one
  tfae_have 3 → 1 := not_isSensitiveCA_of_isAlmostEquicontinuousCA
  tfae_finish

end KurkaOneDim

section BurkheadAndCollar

variable {d : ℕ} {A : Type*}

/-- Disjoint-block shell cylinder at block-radius `[M, M + t)` with block side `k > 0`:
all sites in blocks `q` with `M ≤ latticeNorm q < M + t` match `w`. -/
def blockingShellCylinder (k M t : ℕ) (w : rectBox (fun _ : Fin d ↦ k) → A) :
    Set ((Fin d → ℤ) → A) :=
  ⋂ (q : symBox d (M + t)),
    if M ≤ latticeNorm q.1 ∧ latticeNorm q.1 < M + t then
      patternCylinder w (fun s ↦ q.1 s * (k : ℤ))
    else Set.univ

/-- `blockingShellCylinder` is clopen (both open and closed) over discrete nonempty `A`. -/
theorem isOpen_blockingShellCylinder [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    (k M t : ℕ) (w : rectBox (fun _ : Fin d ↦ k) → A) :
    IsOpen (blockingShellCylinder k M t w) :=
  isOpen_iInter_of_finite fun _ ↦ by
    split_ifs
    · exact isOpen_patternCylinder w _
    · exact isOpen_univ

/-- `blockingShellCylinder` is closed over discrete nonempty `A`. -/
theorem isClosed_blockingShellCylinder [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    (k M t : ℕ) (w : rectBox (fun _ : Fin d ↦ k) → A) :
    IsClosed (blockingShellCylinder k M t w) :=
  isClosed_iInter fun _ ↦ by
    split_ifs
    · exact isClosed_patternCylinder w _
    · exact isClosed_univ

private lemma block_coord_unique {d k : ℕ} (hk : 0 < k) (v q j : Fin d → ℤ)
    (hj : j ∈ rectBox (fun _ ↦ k)) (hv : v = (fun s ↦ q s * (k : ℤ)) + j) :
    q = (fun s ↦ v s / (k : ℤ)) ∧ j = (fun s ↦ v s % (k : ℤ)) := by
  have hqs : ∀ s, q s = v s / (k : ℤ) := by
    intro s
    have hvs : v s = (k : ℤ) * q s + j s := by
      have := congrFun hv s
      simp only [Pi.add_apply] at this
      linarith
    have hjs := (mem_rectBox_iff.mp hj) s
    rw [hvs, Int.mul_add_ediv_left _ _ (Int.ofNat_ne_zero.mpr hk.ne'),
      Int.ediv_eq_zero_of_lt hjs.1 hjs.2, add_zero]
  have hq : q = fun s ↦ v s / (k : ℤ) := funext hqs
  refine ⟨hq, ?_⟩
  ext s
  have hvs := congrFun hv s
  simp only [Pi.add_apply] at hvs
  have hjs := (mem_rectBox_iff.mp hj) s
  rw [hvs, mul_comm (q s) (k : ℤ), Int.mul_add_emod_self_left,
    Int.emod_eq_of_lt hjs.1 hjs.2]

private lemma natAbs_mul_add_le {q j : ℤ} {B k : ℕ} (hq : q.natAbs ≤ B)
    (hj0 : 0 ≤ j) (hjk : j < k) :
    (q * (k : ℤ) + j).natAbs ≤ (B + 1) * k := by
  have hq_bd : -(B : ℤ) ≤ q ∧ q ≤ (B : ℤ) := by omega
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  have hlo : -(((B + 1 : ℕ) : ℤ) * (k : ℤ)) ≤ q * (k : ℤ) + j := by
    have : -(((B + 1 : ℕ) : ℤ) * (k : ℤ)) ≤ q * (k : ℤ) := by
      push_cast
      nlinarith
    omega
  have hhi : q * (k : ℤ) + j ≤ ((B + 1 : ℕ) : ℤ) * (k : ℤ) := by
    have : q * (k : ℤ) ≤ (B : ℤ) * (k : ℤ) := by nlinarith
    have h1 : (B : ℤ) * (k : ℤ) + (k : ℤ) = ((B + 1 : ℕ) : ℤ) * (k : ℤ) := by
      push_cast
      ring
    omega
  have hnat : ((q * (k : ℤ) + j).natAbs : ℤ) ≤ ((B + 1 : ℕ) : ℤ) * (k : ℤ) := by omega
  exact Int.ofNat_le.mp (by rw [Nat.cast_mul]; exact hnat)

private lemma wall_step_collar {d k M t r : ℕ} (hk : 0 < k) (htk : r ≤ t * k) (hM : 0 < M)
    {m u : Fin d → ℤ} (hm : ∀ s : Fin d, -(((M - 1 : ℕ) : ℤ) * k) ≤ m s ∧ m s < (M : ℤ) * k)
    (hu : u ∈ symBox d r) :
    (∀ s : Fin d, -(((M - 1 : ℕ) : ℤ) * k) ≤ m s + u s ∧ m s + u s < (M : ℤ) * k) ∨
      (M ≤ latticeNorm (fun s ↦ (m s + u s) / (k : ℤ)) ∧
        latticeNorm (fun s ↦ (m s + u s) / (k : ℤ)) < M + t ∧
        ∀ s : Fin d, 0 ≤ (m s + u s) % (k : ℤ) ∧ (m s + u s) % (k : ℤ) < k) := by
  by_cases hmI : ∀ s : Fin d, -(((M - 1 : ℕ) : ℤ) * k) ≤ m s + u s ∧ m s + u s < (M : ℤ) * k
  · exact Or.inl hmI
  · right
    let q : Fin d → ℤ := fun s ↦ (m s + u s) / (k : ℤ)
    have hkz : (0 : ℤ) < k := Nat.cast_pos.mpr hk
    have hbox : ∀ s, -(((M + t - 1 : ℕ) : ℤ) * k) ≤ m s + u s ∧
        m s + u s < ((M + t : ℕ) : ℤ) * k := by
      intro s
      have hms := hm s
      have hus := (latticeNorm_le_iff.mp (mem_symBox_iff.mp hu)) s
      have hus_int : -(r : ℤ) ≤ u s ∧ u s ≤ (r : ℤ) := by omega
      have htr : (r : ℤ) ≤ (t : ℤ) * (k : ℤ) := by exact_mod_cast htk
      have hM1 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
      have hMt1 : ((M + t - 1 : ℕ) : ℤ) = (M : ℤ) + (t : ℤ) - 1 := by omega
      have hMt : ((M + t : ℕ) : ℤ) = (M : ℤ) + (t : ℤ) := by omega
      rw [hM1] at hms
      rw [hMt1, hMt]
      constructor
      · have h_id : -(((M : ℤ) + t - 1) * k) = -(((M : ℤ) - 1) * k) - t * k := by ring
        linarith
      · have h_id : ((M : ℤ) + t) * k = (M : ℤ) * k + t * k := by ring
        linarith
    have hq_lt : latticeNorm q < M + t := by
      by_contra hle
      rw [not_lt] at hle
      have hex : ∃ s, M + t ≤ (q s).natAbs := by
        by_contra! hall
        have hall' : ∀ s, (q s).natAbs ≤ M + t - 1 := fun s ↦ Nat.le_pred_of_lt (hall s)
        have hle' := latticeNorm_le_iff.mpr hall'
        omega
      obtain ⟨s, hs⟩ := hex
      have hbs := hbox s
      have hMt : -((M + t - 1 : ℕ) : ℤ) ≤ q s ∧ q s < (M + t : ℤ) := by
        constructor
        · have hdiv := Int.ediv_le_ediv hkz hbs.1
          have hmul :
              -(((M + t - 1 : ℕ) : ℤ) * (k : ℤ)) = (k : ℤ) * (-((M + t - 1 : ℕ) : ℤ)) := by
            ring
          rwa [hmul, Int.mul_ediv_cancel_left _ hkz.ne'] at hdiv
        · exact (Int.ediv_lt_iff_lt_mul hkz).mpr (by rw [mul_comm] at hbs; exact hbs.2)
      omega
    have hM_le : M ≤ latticeNorm q := by
      by_contra hlt
      rw [not_le] at hlt
      apply hmI
      intro s
      have hqs := (latticeNorm_le_iff.mp (Nat.le_sub_one_of_lt hlt)) s
      have hdecomp : m s + u s = (k : ℤ) * q s + (m s + u s) % (k : ℤ) :=
        (Int.mul_ediv_add_emod (m s + u s) (k : ℤ)).symm
      have hmod_lo : 0 ≤ (m s + u s) % (k : ℤ) := Int.emod_nonneg _ hkz.ne'
      have hmod_hi : (m s + u s) % (k : ℤ) < k := Int.emod_lt_of_pos _ hkz
      have hq_bd : -((M - 1 : ℕ) : ℤ) ≤ q s ∧ q s ≤ ((M - 1 : ℕ) : ℤ) := by omega
      have hq_lo : -(((M - 1 : ℕ) : ℤ) * (k : ℤ)) ≤ (k : ℤ) * q s := by nlinarith
      have hq_hi : (k : ℤ) * q s ≤ ((M - 1 : ℕ) : ℤ) * (k : ℤ) := by nlinarith
      have hMk : ((M - 1 : ℕ) : ℤ) * (k : ℤ) + (k : ℤ) = (M : ℤ) * (k : ℤ) := by
        have hM1 : ((M - 1 : ℕ) : ℤ) + 1 = (M : ℤ) := by omega
        calc ((M - 1 : ℕ) : ℤ) * (k : ℤ) + (k : ℤ)
            = (((M - 1 : ℕ) : ℤ) + 1) * (k : ℤ) := by ring
          _ = (M : ℤ) * (k : ℤ) := by rw [hM1]
      exact ⟨by linarith, by linarith⟩
    exact ⟨hM_le, hq_lt, fun s ↦ ⟨Int.emod_nonneg _ hkz.ne', Int.emod_lt_of_pos _ hkz⟩⟩

/-- Every configuration in `blockingShellCylinder k M t w` (for `0 < k`, `r ≤ t * k`, `0 < M`,
and fully blocking `w`) has eventually periodic central trace on `[-(M - 1)k, Mk)^d` under
`caOfLocalRule r f`. -/
theorem eventuallyPeriodic_trace_of_mem_blockingShellCylinder [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {r k M t : ℕ} (hk : 0 < k) (htk : r ≤ t * k) (hM : 0 < M)
    {f : (symBox d r → A) → A} {w : rectBox (fun _ : Fin d ↦ k) → A}
    (hw : IsFullyBlockingPattern (caOfLocalRule r f) (fun _ ↦ k) w)
    {x : (Fin d → ℤ) → A} (hx : x ∈ blockingShellCylinder k M t w) :
    ∃ m p : ℕ, 0 < p ∧ ∀ s ≥ m, ∀ v : Fin d → ℤ,
      (∀ u : Fin d, -(((M - 1 : ℕ) : ℤ) * k) ≤ v u ∧ v u < (M : ℤ) * k) →
      (caOfLocalRule r f)^[s + p] x v = (caOfLocalRule r f)^[s] x v := by
  let F := caOfLocalRule r f
  have hca : IsCellularAutomaton F := isCellularAutomaton_caOfLocalRule r f
  let L : ℕ := (M + t) * k
  let off : Fin d → ℤ := fun _ ↦ (L : ℤ)
  let P : ℕ := 2 * L + 1
  let perPat : rectBox (fun _ : Fin d ↦ P) → A := fun j ↦ x (j.1 - off)
  let y : (Fin d → ℤ) → A :=
    SymbolicDynamics.FullShift.shift off (periodicExtend (fun _ ↦ P) (fun _ ↦ by dsimp [P]; omega)
      perPat)
  have hy_sp : IsSpatiallyPeriodic y := by
    obtain ⟨q, hq_pos, hq_eq⟩ :=
      isSpatiallyPeriodic_periodicExtend (fun _ : Fin d ↦ P) (fun _ ↦ by dsimp [P]; omega) perPat
    refine ⟨q, hq_pos, fun s ↦ ?_⟩
    change SymbolicDynamics.FullShift.shift (Pi.single s (q s : ℤ))
        (SymbolicDynamics.FullShift.shift off _) = SymbolicDynamics.FullShift.shift off _
    rw [← SymbolicDynamics.FullShift.shift_add, add_comm,
      SymbolicDynamics.FullShift.shift_add, hq_eq s]
  have hxy_box : ∀ j : Fin d → ℤ, latticeNorm j ≤ L → x j = y j := by
    intro j hj
    have hj_box : j + off ∈ rectBox (fun _ : Fin d ↦ P) := by
      rw [mem_rectBox_iff]
      intro s
      have hjs := (latticeNorm_le_iff.mp hj) s
      dsimp [off, P]
      omega
    have hyj : y j = x j := by
      dsimp [y]
      rw [add_comm off j, periodicExtend_eq_on_rectBox _ _ perPat ⟨j + off, hj_box⟩]
      dsimp [perPat]
      simp only [add_sub_cancel_right]
    exact hyj.symm
  let blockOrigin : (Fin d → ℤ) → (Fin d → ℤ) := fun q s ↦ q s * (k : ℤ)
  have hx_cyl : ∀ q, M ≤ latticeNorm q → latticeNorm q < M + t →
      x ∈ patternCylinder w (blockOrigin q) := by
    intro q hM_le hlt
    have hmem := Set.mem_iInter.mp hx ⟨q, mem_symBox_iff.mpr hlt.le⟩
    simpa only [hM_le, hlt, and_self, ↓reduceIte] using hmem
  have hy_cyl : ∀ q, M ≤ latticeNorm q → latticeNorm q < M + t →
      y ∈ patternCylinder w (blockOrigin q) := by
    intro q hM_le hlt ⟨j, hj⟩
    rw [← hx_cyl q hM_le hlt ⟨j, hj⟩]
    refine (hxy_box (blockOrigin q + j) ?_).symm
    rw [latticeNorm_le_iff]
    intro s
    have hqs : (q s).natAbs ≤ M + t - 1 :=
      (latticeNorm_le_iff.mp (Nat.le_sub_one_of_lt hlt)) s
    have hjs := (mem_rectBox_iff.mp hj) s
    dsimp [blockOrigin, L]
    have hmul := natAbs_mul_add_le hqs hjs.1 hjs.2
    rwa [Nat.sub_add_cancel (by omega)] at hmul
  let I : Set (Fin d → ℤ) :=
    {m | ∀ s : Fin d, -(((M - 1 : ℕ) : ℤ) * k) ≤ m s ∧ m s < (M : ℤ) * k}
  let W : Set (Fin d → ℤ) :=
    {m | ∃ q : Fin d → ℤ, M ≤ latticeNorm q ∧ latticeNorm q < M + t ∧
      m - blockOrigin q ∈ rectBox (fun _ ↦ k)}
  have hstep : ∀ m ∈ I, ∀ u ∈ symBox d r, m + u ∈ I ∪ W := by
    intro m hm u hu
    rcases wall_step_collar hk htk hM hm hu with hI | ⟨hM_le, hlt, hmod⟩
    · exact Or.inl hI
    · exact Or.inr ⟨_, hM_le, hlt, mem_rectBox_iff.mpr fun s ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, blockOrigin]
        have heq := Int.mul_ediv_add_emod (m s + u s) (k : ℤ)
        rw [mul_comm] at heq
        have hsub : m s + u s - (m s + u s) / (k : ℤ) * (k : ℤ) = (m s + u s) % (k : ℤ) := by
          omega
        rw [hsub]
        exact hmod s⟩
  have hI_eq : ∀ m ∈ I, x m = y m := by
    intro m hm
    refine hxy_box m ?_
    rw [latticeNorm_le_iff]
    intro s
    have hms := hm s
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have h1 : ((M - 1 : ℕ) : ℤ) ≤ ((M + t : ℕ) : ℤ) := by omega
    have h2 : (M : ℤ) ≤ ((M + t : ℕ) : ℤ) := by omega
    have hlo : -(((M + t : ℕ) : ℤ) * (k : ℤ)) ≤ m s := by nlinarith
    have hhi : m s ≤ ((M + t : ℕ) : ℤ) * (k : ℤ) := by nlinarith
    have hnat : ((m s).natAbs : ℤ) ≤ ((M + t : ℕ) : ℤ) * (k : ℤ) := by omega
    dsimp [L]
    exact Int.ofNat_le.mp (by rw [Nat.cast_mul]; exact hnat)
  have hW_eq : ∀ n : ℕ, ∀ z ∈ W, F^[n] x z = F^[n] y z := by
    intro n z ⟨q, hM_le, hlt, hz_box⟩
    have heq := IsFullyBlockingPattern.eq_on_translate hca.2 hw (blockOrigin q)
      (hx_cyl q hM_le hlt) (hy_cyl q hM_le hlt) n hz_box
    simpa only [add_sub_cancel] using heq
  obtain ⟨m, p, hp_pos, hy_per⟩ := isEventuallyPeriodic_of_isSpatiallyPeriodic hca.2 hy_sp
  refine ⟨m, p, hp_pos, fun s hs v hv ↦ ?_⟩
  have heq1 := caOfLocalRule_iterate_eq_of_wall hstep hI_eq hW_eq (s + p) hv
  have heq2 := caOfLocalRule_iterate_eq_of_wall hstep hI_eq hW_eq s hv
  have hy_step : F^[s + p] y = F^[s] y := by
    rw [show s + p = (s - m) + (p + m) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, hy_per.eq, ← Function.iterate_add_apply,
      show (s - m) + m = s by omega]
  rw [heq1, hy_step, ← heq2]

/-- Burkhead's blocking theorem: in any dimension `d`, if `F = caOfLocalRule r f` admits a fully
blocking pattern of size `k^d` with `k ≥ r`, then `F` is almost equicontinuous. -/
theorem isAlmostEquicontinuousCA_of_exists_fullyBlockingPattern [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] {r k : ℕ} {f : (symBox d r → A) → A}
    (hk : r ≤ k) (w : rectBox (fun _ : Fin d ↦ k) → A)
    (hw : IsFullyBlockingPattern (caOfLocalRule r f) (fun _ ↦ k) w) :
    IsAlmostEquicontinuousCA (caOfLocalRule r f) := by
  by_cases hA : IsEmpty A
  · rw [isAlmostEquicontinuousCA_iff]
    refine ⟨Set.univ, fun x _ ↦ isEmptyElim (x fun _ ↦ 0), IsGδ.univ, dense_univ⟩
  rw [not_isEmpty_iff] at hA
  rcases eq_or_ne k 0 with rfl | hk_pos
  · obtain rfl : r = 0 := Nat.le_zero.mp hk
    exact isAlmostEquicontinuousCA_of_isEquicontinuousCA (isEquicontinuousCA_caOfLocalRule_zero f)
  have hk_pos' : 0 < k := Nat.pos_of_ne_zero hk_pos
  let F := caOfLocalRule r f
  have hca : IsCellularAutomaton F := isCellularAutomaton_caOfLocalRule r f
  let blockOrigin : (Fin d → ℤ) → (Fin d → ℤ) := fun q s ↦ q s * (k : ℤ)
  let U : ℕ → Set ((Fin d → ℤ) → A) := fun m ↦ ⋃ j : ℕ, blockingShellCylinder k (m + 1 + j) 1 w
  have hU_open : ∀ m : ℕ, IsOpen (U m) := fun m ↦
    isOpen_iUnion fun j ↦ isOpen_blockingShellCylinder k (m + 1 + j) 1 w
  have hU_dense : ∀ m : ℕ, Dense (U m) := by
    intro m
    rw [dense_iff_inter_open]
    intro V hV hVne
    obtain ⟨x₀, hx₀V⟩ := hVne
    obtain ⟨J, u, hu, hpi⟩ := isOpen_pi_iff.mp hV x₀ hx₀V
    let R : ℕ := J.sup latticeNorm
    let j : ℕ := max 0 (R + 1 - (m + 1))
    let M : ℕ := m + 1 + j
    have hR_lt : R < M := by dsimp [M, j]; omega
    let qCoord : (Fin d → ℤ) → (Fin d → ℤ) := fun v s ↦ v s / (k : ℤ)
    let rCoord : (Fin d → ℤ) → (Fin d → ℤ) := fun v s ↦ v s % (k : ℤ)
    have hrCoord_box : ∀ v, rCoord v ∈ rectBox (fun _ ↦ k) := fun v ↦
      mem_rectBox_iff.mpr fun s ↦
        ⟨Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hk_pos),
         Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hk_pos')⟩
    let y : (Fin d → ℤ) → A := fun v ↦
      if latticeNorm (qCoord v) = M then w ⟨rCoord v, hrCoord_box v⟩ else x₀ v
    have hyV : y ∈ V := by
      refine hpi fun v hv ↦ ?_
      have hv_norm : latticeNorm v ≤ R := Finset.le_sup (f := latticeNorm) hv
      have hq_lt : latticeNorm (qCoord v) < M := by
        refine lt_of_le_of_lt (latticeNorm_le_iff.mpr fun s ↦ ?_) hR_lt
        have hvs : (v s).natAbs ≤ R := (latticeNorm_le_iff.mp hv_norm) s
        have hkz : (0 : ℤ) < k := Nat.cast_pos.mpr hk_pos'
        have habs : (v s / (k : ℤ)).natAbs ≤ (v s).natAbs := by
          by_cases hneg : 0 ≤ v s
          · have h0 : 0 ≤ v s / (k : ℤ) := Int.ediv_nonneg hneg hkz.le
            have hdecomp := (Int.mul_ediv_add_emod (v s) (k : ℤ)).symm
            have hmod_lo : 0 ≤ v s % (k : ℤ) := Int.emod_nonneg _ hkz.ne'
            have hdiv : v s / (k : ℤ) ≤ v s := by nlinarith
            omega
          · push Not at hneg
            have hneg_q : v s / (k : ℤ) < 0 := (Int.ediv_lt_iff_lt_mul hkz).mpr (by omega)
            have hdecomp := (Int.mul_ediv_add_emod (v s) (k : ℤ)).symm
            have hmod_hi : v s % (k : ℤ) ≤ (k : ℤ) - 1 := by
              have := Int.emod_lt_of_pos (v s) hkz
              omega
            have hkq : ((k : ℤ) - 1) * (v s / (k : ℤ)) ≤ -((k : ℤ) - 1) := by nlinarith
            have hle_q : v s ≤ v s / (k : ℤ) := by nlinarith
            omega
        exact habs.trans hvs
      have hy_eq : y v = x₀ v := by dsimp [y]; simp only [hq_lt.ne, ↓reduceIte]
      rw [hy_eq]
      exact (hu v hv).2
    have hy_shell : y ∈ blockingShellCylinder k M 1 w := by
      refine Set.mem_iInter.mpr fun ⟨q, hq⟩ ↦ ?_
      split_ifs with hqm
      · intro ⟨j', hj'⟩
        dsimp only at hqm
        have hqm_eq : latticeNorm q = M := by omega
        obtain ⟨hq', hj''⟩ := block_coord_unique hk_pos' (blockOrigin q + j') q j' hj' rfl
        have hq_eq : latticeNorm (fun s ↦ (blockOrigin q + j') s / (k : ℤ)) = M := by
          rw [← hq', hqm_eq]
        dsimp [blockOrigin] at hq_eq hj''
        dsimp [y, qCoord, rCoord]
        simp only [hq_eq, ↓reduceIte]
        congr 1
        exact Subtype.ext hj''.symm
      · exact Set.mem_univ _
    exact ⟨y, hyV, Set.mem_iUnion.mpr ⟨j, hy_shell⟩⟩
  have hBaire : BaireSpace ((Fin d → ℤ) → A) := baireSpace_config
  have h_inter_dense : Dense (⋂ m : ℕ, U m) := BaireSpace.baire_property U hU_open hU_dense
  have h_inter_gdelta : IsGδ (⋂ m : ℕ, U m) := IsGδ.iInter_of_isOpen hU_open
  rw [isAlmostEquicontinuousCA_iff]
  refine ⟨⋂ m : ℕ, U m, fun x hx ↦ ?_, h_inter_gdelta, h_inter_dense⟩
  rw [mem_equicontinuityPts_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨j, hx_shell⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx N)
  let M : ℕ := N + 1 + j
  let L : ℕ := (M + 1) * k
  refine ⟨(2 : ℝ)⁻¹ ^ L, pow_pos (by norm_num) L, fun y hy n ↦ ?_⟩
  refine lt_trans (caDist_lt_inv_two_pow_iff.mpr fun v hv ↦ ?_) hN
  have hxy_box : ∀ z : Fin d → ℤ, latticeNorm z ≤ L → x z = y z :=
    caDist_lt_inv_two_pow_iff.mp hy
  have hM_pos : 0 < M := by dsimp [M]; omega
  let I : Set (Fin d → ℤ) :=
    {m | ∀ s : Fin d, -(((M - 1 : ℕ) : ℤ) * k) ≤ m s ∧ m s < (M : ℤ) * k}
  let W : Set (Fin d → ℤ) :=
    {m | ∃ q : Fin d → ℤ, M ≤ latticeNorm q ∧ latticeNorm q < M + 1 ∧
      m - blockOrigin q ∈ rectBox (fun _ ↦ k)}
  have hstep : ∀ m ∈ I, ∀ u ∈ symBox d r, m + u ∈ I ∪ W := by
    intro m hm u hu
    rcases wall_step_collar (t := 1) hk_pos' (by simpa only [one_mul] using hk) hM_pos hm hu with
      hI | ⟨hM_le, hlt, hmod⟩
    · exact Or.inl hI
    · exact Or.inr ⟨_, hM_le, hlt, mem_rectBox_iff.mpr fun s ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, blockOrigin]
        have heq := Int.mul_ediv_add_emod (m s + u s) (k : ℤ)
        rw [mul_comm] at heq
        have hsub : m s + u s - (m s + u s) / (k : ℤ) * (k : ℤ) = (m s + u s) % (k : ℤ) := by
          omega
        rw [hsub]
        exact hmod s⟩
  have hI_eq : ∀ m ∈ I, x m = y m := fun m hm ↦ hxy_box m <| latticeNorm_le_iff.mpr fun s ↦ by
    have hms := hm s
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have h1 : ((M - 1 : ℕ) : ℤ) ≤ ((M + 1 : ℕ) : ℤ) := by omega
    have h2 : (M : ℤ) ≤ ((M + 1 : ℕ) : ℤ) := by omega
    have hlo : -(((M + 1 : ℕ) : ℤ) * (k : ℤ)) ≤ m s := by nlinarith
    have hhi : m s ≤ ((M + 1 : ℕ) : ℤ) * (k : ℤ) := by nlinarith
    have hnat : ((m s).natAbs : ℤ) ≤ ((M + 1 : ℕ) : ℤ) * (k : ℤ) := by omega
    dsimp [L]
    exact Int.ofNat_le.mp (by rw [Nat.cast_mul]; exact hnat)
  have hx_cyl : ∀ q, latticeNorm q = M → x ∈ patternCylinder w (blockOrigin q) := by
    intro q hq
    have hmem := Set.mem_iInter.mp hx_shell ⟨q, mem_symBox_iff.mpr (by omega)⟩
    have hcond : M ≤ latticeNorm q ∧ latticeNorm q < M + 1 := ⟨hq.ge, by omega⟩
    simpa only [M, hcond, and_self, ↓reduceIte, blockOrigin] using hmem
  have hy_cyl : ∀ q, latticeNorm q = M → y ∈ patternCylinder w (blockOrigin q) := by
    intro q hq ⟨j', hj'⟩
    rw [← hx_cyl q hq ⟨j', hj'⟩]
    refine (hxy_box (blockOrigin q + j') ?_).symm
    rw [latticeNorm_le_iff]
    intro s
    have hqs := (latticeNorm_le_iff.mp hq.le) s
    have hjs := (mem_rectBox_iff.mp hj') s
    dsimp [blockOrigin, L]
    exact natAbs_mul_add_le hqs hjs.1 hjs.2
  have hW_eq : ∀ t : ℕ, ∀ z ∈ W, F^[t] x z = F^[t] y z := by
    intro t z ⟨q, hM_le, hlt, hz_box⟩
    have hqm : latticeNorm q = M := by omega
    have heq := IsFullyBlockingPattern.eq_on_translate hca.2 hw (blockOrigin q)
      (hx_cyl q hqm) (hy_cyl q hqm) t hz_box
    simpa only [add_sub_cancel] using heq
  have hvI : v ∈ I := fun s ↦ by
    have hv0 := (latticeNorm_le_iff.mp hv) s
    have hMN : N ≤ M - 1 := by dsimp [M]; omega
    have hv_int : -(N : ℤ) ≤ v s ∧ v s ≤ (N : ℤ) := by omega
    have hk1 : (1 : ℤ) ≤ (k : ℤ) := by omega
    have h1 : (N : ℤ) ≤ ((M - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hMN
    have h2 : (N : ℤ) < (M : ℤ) := by omega
    constructor <;> nlinarith
  exact caOfLocalRule_iterate_eq_of_wall hstep hI_eq hW_eq n hvI

end BurkheadAndCollar

end Papers.arxiv_2509_00933
