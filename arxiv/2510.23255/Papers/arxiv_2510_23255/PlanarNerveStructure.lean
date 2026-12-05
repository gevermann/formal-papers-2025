module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23255.FractalCubes

/-!
# Planar Nerve Structure, No-Corner Condition, $H_2$ Vanishing, and $H_1$ Surjectivity

Deterministic planar ($d = 2$) nerve foundations of Section 6.4 of
`arXiv:2510.23255v2`, proved under standard Lean axioms:
- `isCornerUnitSquare`, `SatisfiesNoCorner`: Definition 6.11 (`def:corner`).
- `subWordAdjacent_of_nonempty_inter_stagePiece`: adjacent-rectangle characterization of nerve
  edges under `SatisfiesNoCorner`.
- `card_le_two_of_mem_nerveComplex_of_noCorner`,
  `not_mem_nerveComplex_of_two_le_of_noCorner`,
  `subsingleton_orientedHomology_nerveComplex_of_noCorner`: Lemma 6.14 (`lem:H2vanish`).
- `moduleFree_nerveComplex_orientedHomology_of_noCorner`,
  `nerveComplex_orientedHomologyEquivCohomology_of_noCorner`: Remark 6.23 (`rem:tosionFree`).
- `IsIsolatingPairEvent`, `finrank_orientedHomology_zero_ge_of_isolatingPair`: deterministic
  isolation step in Theorem 6.13 (`th:H0Growth`, `L1828–1856`).
- `nerveProj_orientedHomology_one_surjective_of_noCorner`: Lemma 6.15 (`lem:H1surjSquare`).

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  `\label{def:corner}` (`L1772–1776`), `\label{th:H0Growth}` isolation (`L1828–1856`),
  `\label{lem:H2vanish}` (`L1949–1963`), `\label{lem:H1surjSquare}` (`L1966–2006`),
  `\label{rem:tosionFree}` (`L2449–2455`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_23255

open Filter Topology PreAbstractSimplicialComplex
open scoped NNReal

/-! ### 1. General-stage mixed-radix coordinates and Definition 6.11 (`def:corner`) -/

/-- Dependent 2D grid index constructor `(x, y) : CubeIndex n` for planar $n : \mathrm{Fin}\,2 \to
\mathbb{N}$. -/
def mkPlanarIdx {n : Fin 2 → ℕ} (x : Fin (n 0)) (y : Fin (n 1)) : CubeIndex n
  | 0 => x
  | 1 => y

@[simp] theorem mkPlanarIdx_zero {n : Fin 2 → ℕ} (x : Fin (n 0)) (y : Fin (n 1)) :
    mkPlanarIdx x y 0 = x := by
  rfl

@[simp] theorem mkPlanarIdx_one {n : Fin 2 → ℕ} (x : Fin (n 0)) (y : Fin (n 1)) :
    mkPlanarIdx x y 1 = y := by
  rfl

theorem fin2_eq_zero_or_one (r : Fin 2) : r = 0 ∨ r = 1 := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] theorem mkPlanarIdx_inj {n : Fin 2 → ℕ} {x₁ x₂ : Fin (n 0)} {y₁ y₂ : Fin (n 1)} :
    mkPlanarIdx x₁ y₁ = mkPlanarIdx x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨hx, hy⟩ ↦ funext fun s ↦ by
    fin_cases s <;> simp [hx, hy]⟩

/-- Mixed-radix coordinate index $0 \le \mathrm{idx}_r(w) < n_r^{k-j}$ of a stage word
`w : StageWord (fun s ↦ ↥(ω s).1) j k` along coordinate `r : Fin d`. -/
def subWordCoordIndex {d : ℕ} {n : Fin d → ℕ} {ω : ℕ → NonemptySubsets (CubeIndex n)}
    (r : Fin d) {j k : ℕ} (w : StageWord (fun s ↦ ↥(ω s).1) j k) : ℕ :=
  wordCoordIndex (n r)
    (projCubeStageWord r (liftSubStageWord (k - j)
      ((stageWordShiftZeroEquiv (fun s ↦ ↥(ω s).1) j k).symm w)))

theorem subWordCoordIndex_lt {d : ℕ} {n : Fin d → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (r : Fin d) {j k : ℕ}
    (w : StageWord (fun s ↦ ↥(ω s).1) j k) :
    subWordCoordIndex r w < n r ^ (k - j) :=
  wordCoordIndex_lt (by have := hn r; omega) _

theorem coe_stageMap_fractalCubeNIFS_apply {d : ℕ} {n : Fin d → ℕ} (hn : ∀ r, 2 ≤ n r)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) {j k : ℕ}
    (w : StageWord (fun s ↦ ↥(ω s).1) j k) (x : UnitCube d) (r : Fin d) :
    (((fractalCubeNIFS hn ω).stageMap w x) r : ℝ) =
      ((x r : ℝ) + (subWordCoordIndex r w : ℝ)) / ((n r : ℝ) ^ (k - j)) := by
  let Φ₁ := (fractalCubeNIFS hn ω).shift j
  let Φ₂ := fractalCubeNIFS hn (fun m ↦ ω (j + m))
  have hshift_eq : ∀ (m : ℕ) (u : StageWord (fun m ↦ ↥(ω (j + m)).1) 0 m),
      Φ₁.stageMap u = Φ₂.stageMap u := by
    intro m
    induction m with
    | zero =>
      intro u
      rw [Φ₁.stageMap_zero 0, Φ₂.stageMap_zero 0]
    | succ m ih =>
      intro u
      rw [Φ₁.stageMap_succ_right (Nat.zero_le m), Φ₂.stageMap_succ_right (Nat.zero_le m),
        ih (phiVertex (Nat.zero_le m) u)]
      dsimp only [Φ₁, Φ₂]
      rw [NonautonomousIFS.shift_map, fractalCubeNIFS_map, fractalCubeNIFS_map]
  let w₀ := (stageWordShiftZeroEquiv (fun s ↦ ↥(ω s).1) j k).symm w
  have hw : w = stageWordShiftZeroEquiv (fun s ↦ ↥(ω s).1) j k w₀ :=
    ((stageWordShiftZeroEquiv (fun s ↦ ↥(ω s).1) j k).apply_symm_apply w).symm
  rw [hw, ← (fractalCubeNIFS hn ω).stageMap_shift_zero j k w₀, hshift_eq (k - j) w₀,
    stageMap_fractalCubeNIFS_coord hn (fun m ↦ ω (j + m)) w₀ x r,
    coe_stageMap_unitIntervalGrid_apply (hn r)]
  dsimp only [subWordCoordIndex]
  rw [(stageWordShiftZeroEquiv (fun s ↦ ↥(ω s).1) j k).symm_apply_apply]

private lemma projCubeStageWord_joint_injective {d : ℕ} {n : Fin d → ℕ} :
    ∀ {ℓ : ℕ} {u v : StageWord (fun _ ↦ CubeIndex n) 0 ℓ},
      (∀ r : Fin d, projCubeStageWord r u = projCubeStageWord r v) → u = v
  | 0, u, v, _ => Subsingleton.elim u v
  | ℓ + 1, u, v, h => by
    have hphi : phiVertex (Nat.zero_le ℓ) u = phiVertex (Nat.zero_le ℓ) v :=
      projCubeStageWord_joint_injective fun r ↦ by
        have hr := congrArg (phiVertex (Nat.zero_le ℓ)) (h r)
        rw [projCubeStageWord_succ, projCubeStageWord_succ] at hr
        rwa [phiVertex_stageWordSnoc, phiVertex_stageWordSnoc] at hr
    have hlast : lastCoord (Nat.zero_le ℓ) u = lastCoord (Nat.zero_le ℓ) v := funext fun r ↦ by
      have hr := congrArg (lastCoord (Nat.zero_le ℓ)) (h r)
      rw [projCubeStageWord_succ, projCubeStageWord_succ] at hr
      rwa [lastCoord_stageWordSnoc, lastCoord_stageWordSnoc] at hr
    rw [← stageWordSnoc_phiVertex_lastCoord (Nat.zero_le ℓ) u,
      ← stageWordSnoc_phiVertex_lastCoord (Nat.zero_le ℓ) v, hphi, hlast]

theorem eq_of_forall_subWordCoordIndex_eq {d : ℕ} {n : Fin d → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} {j k : ℕ}
    {w₁ w₂ : StageWord (fun s ↦ ↥(ω s).1) j k}
    (h : ∀ r : Fin d, subWordCoordIndex r w₁ = subWordCoordIndex r w₂) : w₁ = w₂ := by
  apply (stageWordShiftZeroEquiv (fun s ↦ ↥(ω s).1) j k).symm.injective
  apply injective_liftSubStageWord (k - j)
  exact projCubeStageWord_joint_injective fun r ↦
    wordCoordIndex_injective (by have := hn r; omega) (h r)

@[simp] theorem subWordCoordIndex_of_le {d : ℕ} {n : Fin d → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (r : Fin d) {j k : ℕ} (hkj : k ≤ j)
    (w : StageWord (fun s ↦ ↥(ω s).1) j k) :
    subWordCoordIndex r w = 0 := by
  have hlt := subWordCoordIndex_lt hn r w
  rw [Nat.sub_eq_zero_of_le hkj, pow_zero] at hlt
  omega

@[simp] theorem subWordCoordIndex_stageWordSingle {d : ℕ} {n : Fin d → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (r : Fin d) (j : ℕ) (i : ↥(ω j).1) :
    subWordCoordIndex r (stageWordSingle j i) = (i.1 r : ℕ) := by
  let z0 : UnitCube d := fun _ ↦ ⟨0, by norm_num⟩
  have h1 := coe_stageMap_fractalCubeNIFS_apply hn ω (stageWordSingle j i) z0 r
  rw [(fractalCubeNIFS hn ω).stageMap_stageWordSingle j i, fractalCubeNIFS_map,
    coe_fractalCubeMap_apply] at h1
  have hsub : j + 1 - j = 1 := by omega
  rw [hsub, pow_one] at h1
  dsimp only [z0] at h1
  have hnr0 : (n r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn r; omega)
  rw [div_eq_div_iff hnr0 hnr0] at h1
  have hreal : (subWordCoordIndex r (stageWordSingle j i) : ℝ) = (i.1 r : ℝ) := by
    have h2 := mul_right_cancel₀ hnr0 h1
    linarith
  exact_mod_cast hreal

theorem subWordCoordIndex_xiVertex {d : ℕ} {n : Fin d → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (r : Fin d) {j k ℓ : ℕ} (hjk : j ≤ k) (hkℓ : k ≤ ℓ)
    (u : StageWord (fun s ↦ ↥(ω s).1) j k) (v : StageWord (fun s ↦ ↥(ω s).1) k ℓ) :
    subWordCoordIndex r (xiVertex hjk hkℓ u v) =
      n r ^ (ℓ - k) * subWordCoordIndex r u + subWordCoordIndex r v := by
  let z0 : UnitCube d := fun _ ↦ ⟨0, by norm_num⟩
  have h1 := coe_stageMap_fractalCubeNIFS_apply hn ω (xiVertex hjk hkℓ u v) z0 r
  rw [(fractalCubeNIFS hn ω).stageMap_xiVertex hjk hkℓ u v] at h1
  dsimp only [Function.comp_apply] at h1
  rw [coe_stageMap_fractalCubeNIFS_apply hn ω u _ r,
    coe_stageMap_fractalCubeNIFS_apply hn ω v z0 r] at h1
  dsimp only [z0] at h1
  have hnr_pos : (0 : ℝ) < (n r : ℝ) := by have := hn r; positivity
  have hp1 : (n r : ℝ) ^ (k - j) ≠ 0 := pow_ne_zero _ hnr_pos.ne'
  have hp2 : (n r : ℝ) ^ (ℓ - k) ≠ 0 := pow_ne_zero _ hnr_pos.ne'
  have hp3 : (n r : ℝ) ^ (ℓ - j) = (n r : ℝ) ^ (k - j) * (n r : ℝ) ^ (ℓ - k) := by
    rw [← pow_add]; congr 1; omega
  rw [hp3] at h1
  field_simp [hp1, hp2] at h1
  have hreal : (subWordCoordIndex r (xiVertex hjk hkℓ u v) : ℝ) =
      ((n r ^ (ℓ - k) * subWordCoordIndex r u + subWordCoordIndex r v : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hreal

@[simp] theorem subWordCoordIndex_stageWordSnoc {d : ℕ} {n : Fin d → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (r : Fin d) {j k : ℕ} (hjk : j ≤ k)
    (u : StageWord (fun s ↦ ↥(ω s).1) j k) (i : ↥(ω k).1) :
    subWordCoordIndex r (stageWordSnoc hjk u i) =
      n r * subWordCoordIndex r u + (i.1 r : ℕ) := by
  rw [stageWordSnoc_def, subWordCoordIndex_xiVertex hn r hjk (Nat.le_succ k),
    subWordCoordIndex_stageWordSingle hn r k i, show k + 1 - k = 1 by omega, pow_one]

/-- Predicate that $x \in [0, 1]^2$ is one of the four corners $(0, 0), (1, 0), (0, 1), (1, 1)$
(`def:corner`, `L1775`). -/
abbrev isCornerUnitSquare (x : UnitCube 2) : Prop :=
  ((x 0 : ℝ) = 0 ∨ (x 0 : ℝ) = 1) ∧ ((x 1 : ℝ) = 0 ∨ (x 1 : ℝ) = 1)

/-- Explicit 4-point corner Finset `{(0,0), (1,0), (0,1), (1,1)}` in `UnitCube 2`. -/
abbrev unitSquareCorners : Set (UnitCube 2) :=
  {![⟨0, by norm_num⟩, ⟨0, by norm_num⟩],
   ![⟨1, by norm_num⟩, ⟨0, by norm_num⟩],
   ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩],
   ![⟨1, by norm_num⟩, ⟨1, by norm_num⟩]}

theorem isCornerUnitSquare_iff_mem_unitSquareCorners {x : UnitCube 2} :
    isCornerUnitSquare x ↔ x ∈ unitSquareCorners := by
  constructor
  · rintro ⟨h0 | h0, h1 | h1⟩
    · exact Or.inl (funext fun i ↦ by fin_cases i <;> exact Subtype.ext (by assumption))
    · exact Or.inr (Or.inr (Or.inl
        (funext fun i ↦ by fin_cases i <;> exact Subtype.ext (by assumption))))
    · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> exact Subtype.ext (by assumption)))
    · exact Or.inr (Or.inr (Or.inr
        (funext fun i ↦ by fin_cases i <;> exact Subtype.ext (by assumption))))
  · rintro (rfl | rfl | rfl | rfl) <;> simp [isCornerUnitSquare]

/-- **Definition 6.11 (`def:corner`, `L1772–1776`)**: `fractalCubeNIFS hn ω` ($d = 2$) satisfies
the no-corner condition when for every $j \ge 0$, the shifted limit set $J_j$ contains none of the
four corners $(0, 0), (1, 0), (0, 1), (1, 1)$ of $[0, 1]^2$. -/
abbrev SatisfiesNoCorner {n : Fin 2 → ℕ} (hn : ∀ k, 2 ≤ n k)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) : Prop :=
  ∀ j : ℕ, ∀ x ∈ (fractalCubeNIFS hn ω).shiftedLimitSet j, ¬ isCornerUnitSquare x

theorem satisfiesNoCorner_iff_disjoint_unitSquareCorners {n : Fin 2 → ℕ} (hn : ∀ k, 2 ≤ n k)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) :
    SatisfiesNoCorner hn ω ↔
      ∀ j : ℕ, Disjoint ((fractalCubeNIFS hn ω).shiftedLimitSet j) unitSquareCorners := by
  simp only [SatisfiesNoCorner, Set.disjoint_left, isCornerUnitSquare_iff_mem_unitSquareCorners]

/-! ### 2. Adjacency of overlapping pieces, Lemma 6.14 (`lem:H2vanish`), and Remark 6.23 -/

/-- Under `SatisfiesNoCorner`, any two distinct words `u ≠ v` in `StageWord ... j k` ($j < k$)
with intersecting `stagePiece`s $f_u(J_k) \cap f_v(J_k) \ne \emptyset$ differ by `1` in
`subWordCoordIndex` in one coordinate and agree in the other. -/
theorem subWordAdjacent_of_nonempty_inter_stagePiece {n : Fin 2 → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω)
    {j k : ℕ} {u v : StageWord (fun s ↦ ↥(ω s).1) j k} (hne : u ≠ v)
    (hinter : ((fractalCubeNIFS hn ω).stagePiece j k u ∩
      (fractalCubeNIFS hn ω).stagePiece j k v).Nonempty) :
    ∃ r : Fin 2,
      (subWordCoordIndex r u + 1 = subWordCoordIndex r v ∨
        subWordCoordIndex r v + 1 = subWordCoordIndex r u) ∧
      ∀ s : Fin 2, s ≠ r → subWordCoordIndex s u = subWordCoordIndex s v := by
  let Φ := fractalCubeNIFS hn ω
  rw [Φ.stagePiece_def, Φ.stagePiece_def] at hinter
  rcases hinter with ⟨z, ⟨x, hxJ, hxu⟩, ⟨y, hyJ, hyv⟩⟩
  have hcoord : ∀ r : Fin 2,
      subWordCoordIndex r u = subWordCoordIndex r v ∨
      (subWordCoordIndex r u + 1 = subWordCoordIndex r v ∧ (x r : ℝ) = 1 ∧ (y r : ℝ) = 0) ∨
      (subWordCoordIndex r v + 1 = subWordCoordIndex r u ∧ (x r : ℝ) = 0 ∧ (y r : ℝ) = 1) := by
    intro r
    have hpow_pos : (0 : ℝ) < (n r : ℝ) ^ (k - j) := by have := hn r; positivity
    have hzr : (((Φ.stageMap u x) r : ℝ)) = (((Φ.stageMap v y) r : ℝ)) := by rw [hxu, hyv]
    rw [coe_stageMap_fractalCubeNIFS_apply hn ω u x r,
      coe_stageMap_fractalCubeNIFS_apply hn ω v y r,
      div_eq_div_iff hpow_pos.ne' hpow_pos.ne'] at hzr
    have h_eq : (x r : ℝ) + (subWordCoordIndex r u : ℝ) =
        (y r : ℝ) + (subWordCoordIndex r v : ℝ) := by nlinarith
    have hx0 := (x r).2.1; have hx1 := (x r).2.2
    have hy0 := (y r).2.1; have hy1 := (y r).2.2
    have h1 : (subWordCoordIndex r u : ℝ) ≤ (subWordCoordIndex r v : ℝ) + 1 := by linarith
    have h2 : (subWordCoordIndex r v : ℝ) ≤ (subWordCoordIndex r u : ℝ) + 1 := by linarith
    have hn1 : subWordCoordIndex r u ≤ subWordCoordIndex r v + 1 := by exact_mod_cast h1
    have hn2 : subWordCoordIndex r v ≤ subWordCoordIndex r u + 1 := by exact_mod_cast h2
    rcases eq_or_ne (subWordCoordIndex r u) (subWordCoordIndex r v) with heq | hne_idx
    · exact Or.inl heq
    · rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · have hstep : subWordCoordIndex r u + 1 = subWordCoordIndex r v := by omega
        have hstep_r : (subWordCoordIndex r v : ℝ) = (subWordCoordIndex r u : ℝ) + 1 := by
          exact_mod_cast hstep.symm
        exact Or.inr (Or.inl ⟨hstep, by linarith, by linarith⟩)
      · have hstep : subWordCoordIndex r v + 1 = subWordCoordIndex r u := by omega
        have hstep_r : (subWordCoordIndex r u : ℝ) = (subWordCoordIndex r v : ℝ) + 1 := by
          exact_mod_cast hstep.symm
        exact Or.inr (Or.inr ⟨hstep, by linarith, by linarith⟩)
  rcases hcoord 0 with h0_eq | ⟨h0_step, hx0, _⟩ | ⟨h0_step, hx0, _⟩
  · rcases hcoord 1 with h1_eq | ⟨h1_step, _, _⟩ | ⟨h1_step, _, _⟩
    · exfalso
      refine hne (eq_of_forall_subWordCoordIndex_eq hn fun r ↦ ?_)
      fin_cases r
      · exact h0_eq
      · exact h1_eq
    · refine ⟨1, Or.inl h1_step, fun s hs ↦ ?_⟩
      fin_cases s
      · exact h0_eq
      · exact (hs rfl).elim
    · refine ⟨1, Or.inr h1_step, fun s hs ↦ ?_⟩
      fin_cases s
      · exact h0_eq
      · exact (hs rfl).elim
  · rcases hcoord 1 with h1_eq | ⟨_, hx1, _⟩ | ⟨_, hx1, _⟩
    · refine ⟨0, Or.inl h0_step, fun s hs ↦ ?_⟩
      fin_cases s
      · exact (hs rfl).elim
      · exact h1_eq
    · exact False.elim (hnc k x hxJ ⟨Or.inr hx0, Or.inr hx1⟩)
    · exact False.elim (hnc k x hxJ ⟨Or.inr hx0, Or.inl hx1⟩)
  · rcases hcoord 1 with h1_eq | ⟨_, hx1, _⟩ | ⟨_, hx1, _⟩
    · refine ⟨0, Or.inr h0_step, fun s hs ↦ ?_⟩
      fin_cases s
      · exact (hs rfl).elim
      · exact h1_eq
    · exact False.elim (hnc k x hxJ ⟨Or.inl hx0, Or.inr hx1⟩)
    · exact False.elim (hnc k x hxJ ⟨Or.inl hx0, Or.inl hx1⟩)

private lemma parity_ne_of_subWordAdjacent {n : Fin 2 → ℕ} {ω : ℕ → NonemptySubsets (CubeIndex n)}
    {j k : ℕ} {u v : StageWord (fun s ↦ ↥(ω s).1) j k}
    (hadj : ∃ r : Fin 2,
      (subWordCoordIndex r u + 1 = subWordCoordIndex r v ∨
        subWordCoordIndex r v + 1 = subWordCoordIndex r u) ∧
      ∀ s : Fin 2, s ≠ r → subWordCoordIndex s u = subWordCoordIndex s v) :
    (subWordCoordIndex 0 u + subWordCoordIndex 1 u) % 2 ≠
      (subWordCoordIndex 0 v + subWordCoordIndex 1 v) % 2 := by
  rcases hadj with ⟨r, hstep, heq⟩
  rcases fin2_eq_zero_or_one r with rfl | rfl
  · have h1 := heq 1 (by decide)
    omega
  · have h0 := heq 0 (by decide)
    omega

/-- **Lemma 6.14 (`lem:H2vanish`, `L1949–1963`, face-cardinality form)**: under
`SatisfiesNoCorner hn ω`, for every $0 \le j \le k$ (in particular $j < k$), every simplex
$\sigma \in \mathcal{N}_{j, k}$ has cardinality `#σ ≤ 2`. -/
theorem card_le_two_of_mem_nerveComplex_of_noCorner {n : Fin 2 → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω)
    {j k : ℕ} {σ : Finset (StageWord (fun s ↦ ↥(ω s).1) j k)}
    (hσ : σ ∈ (fractalCubeNIFS hn ω).nerveComplex j k) :
    σ.card ≤ 2 := by
  by_contra hgt
  have hcard3 : 2 < σ.card := by omega
  obtain ⟨τ, hτσ, hτ_card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ σ.card)
  let _ : LinearOrder (StageWord (fun s ↦ ↥(ω s).1) j k) :=
    IsWellOrder.linearOrder WellOrderingRel
  let emb := τ.orderEmbOfFin hτ_card
  let u₀ := emb 0; let u₁ := emb 1; let u₂ := emb 2
  have h01_ne : u₀ ≠ u₁ := fun h ↦ absurd (emb.injective h) (by decide)
  have h12_ne : u₁ ≠ u₂ := fun h ↦ absurd (emb.injective h) (by decide)
  have h02_ne : u₀ ≠ u₂ := fun h ↦ absurd (emb.injective h) (by decide)
  obtain ⟨_, hne_inter⟩ := ((fractalCubeNIFS hn ω).mem_nerveComplex_iff.mp hσ)
  obtain ⟨z, hz⟩ := hne_inter
  have hmem_z : ∀ i : Fin 3, z ∈ (fractalCubeNIFS hn ω).stagePiece j k (emb i) := fun i ↦
    Set.mem_iInter₂.mp hz (emb i) (hτσ (Finset.orderEmbOfFin_mem τ hτ_card i))
  have hp01 := parity_ne_of_subWordAdjacent
    (subWordAdjacent_of_nonempty_inter_stagePiece hn hnc h01_ne ⟨z, hmem_z 0, hmem_z 1⟩)
  have hp12 := parity_ne_of_subWordAdjacent
    (subWordAdjacent_of_nonempty_inter_stagePiece hn hnc h12_ne ⟨z, hmem_z 1, hmem_z 2⟩)
  have hp02 := parity_ne_of_subWordAdjacent
    (subWordAdjacent_of_nonempty_inter_stagePiece hn hnc h02_ne ⟨z, hmem_z 0, hmem_z 2⟩)
  omega

/-- **Lemma 6.14 (`lem:H2vanish`, `L1949–1952`, $q$-simplex nonexistence)**: under
`SatisfiesNoCorner hn ω`, for every $q \ge 2$ and $0 \le j < k$, $\mathcal{N}_{j,k}$ contains no
$q$-simplex (`σ.card = q + 1 → σ ∉ nerveComplex j k`). -/
theorem not_mem_nerveComplex_of_two_le_of_noCorner {n : Fin 2 → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω)
    {j k q : ℕ} (hq : 2 ≤ q) {σ : Finset (StageWord (fun s ↦ ↥(ω s).1) j k)}
    (hcard : σ.card = q + 1) :
    σ ∉ (fractalCubeNIFS hn ω).nerveComplex j k := fun hσ ↦ by
  have hle := card_le_two_of_mem_nerveComplex_of_noCorner hn hnc hσ
  omega

/-- Vanishing of $H_q(\mathcal{N}_{j,k}; G) = 0$ for all $q \ge 2$ under `SatisfiesNoCorner`
(`lem:H2vanish`, `L2343–2344`). -/
theorem subsingleton_orientedHomology_nerveComplex_of_noCorner {n : Fin 2 → ℕ}
    (hn : ∀ r, 2 ≤ n r) {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω)
    (j k : ℕ) (G : Type*) [AddCommGroup G] {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton
      (((fractalCubeNIFS hn ω).nerveComplex j k).toPreAbstractSimplicialComplex.OrientedHomology
        G q) :=
  subsingleton_orientedHomology_of_card_le G fun _ hσ ↦
    (card_le_two_of_mem_nerveComplex_of_noCorner hn hnc hσ).trans hq

/-- **Remark 6.23 (`rem:tosionFree`, `L2449–2455`, torsion-freeness / freeness)**: under
`SatisfiesNoCorner hn ω`, $H_q(\mathcal{N}_{j,k}; \mathbb{Z})$ is a free abelian group for every
$j, k, q \in \mathbb{N}$. -/
theorem moduleFree_nerveComplex_orientedHomology_of_noCorner {n : Fin 2 → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω) (j k q : ℕ) :
    Module.Free ℤ
      (((fractalCubeNIFS hn ω).nerveComplex j k).toPreAbstractSimplicialComplex.OrientedHomology
        ℤ q) :=
  moduleFree_orientedHomology_of_card_le_two
    (fun _ hσ ↦ card_le_two_of_mem_nerveComplex_of_noCorner hn hnc hσ) q

/-- **Remark 6.23 (`rem:tosionFree`, `L2451–2454`, UCT isomorphism)**: under
`SatisfiesNoCorner hn ω`, $H_q(\mathcal{N}_{j,k}; \mathbb{Z}) \simeq_{\mathbb{Z}}
H^q(\mathcal{N}_{j,k}; \mathbb{Z})$ for every $j, k, q \in \mathbb{N}$. -/
def nerveComplex_orientedHomologyEquivCohomology_of_noCorner {n : Fin 2 → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} (hnc : SatisfiesNoCorner hn ω) (j k q : ℕ) :
    (((fractalCubeNIFS hn ω).nerveComplex j k).toPreAbstractSimplicialComplex.OrientedHomology
      ℤ q) ≃ₗ[ℤ]
    (((fractalCubeNIFS hn ω).nerveComplex j k).toPreAbstractSimplicialComplex.OrientedCohomology
      ℤ q) := by
  have _ : ∀ s : ℕ, Finite ↥(ω s).1 := fun _ ↦ Set.toFinite _
  have _ : Finite (StageWord (fun s ↦ ↥(ω s).1) j k) :=
    inferInstanceAs (Finite (∀ r : Fin (k - j), ↥(ω (j + r.1)).1))
  have _ : Finite
      ((fractalCubeNIFS hn ω).nerveComplex j k).toPreAbstractSimplicialComplex.vertices :=
    Set.toFinite _
  exact orientedHomologyEquivOrientedCohomologyOfCardLeTwo _
    (fun _ hσ ↦ card_le_two_of_mem_nerveComplex_of_noCorner hn hnc hσ) q

/-! ### 3. Two-step isolating block lemma for Theorem 6.13 (`th:H0Growth`, `L1818–1856`) -/

/-- The two-step isolating block event $B_s$ of Theorem 6.13 (`L1818–1823`) on a pair of planar
subsets `(S_even, S_odd)` ($n_0, n_1 \ge 2$):
`(0, 0) ∈ S_even`, `(1, 0), (0, 1) ∉ S_even`, and `(n_0 - 1, n_1 - 1) ∈ S_odd`,
`(n_0 - 2, n_1 - 1), (n_0 - 1, n_1 - 2) ∉ S_odd`. -/
abbrev IsIsolatingPairEvent {n : Fin 2 → ℕ} (hn : ∀ r, 2 ≤ n r)
    (S_even S_odd : Set (CubeIndex n)) : Prop :=
  (mkPlanarIdx ⟨0, by have := hn 0; omega⟩ ⟨0, by have := hn 1; omega⟩ ∈ S_even) ∧
  (mkPlanarIdx ⟨1, by have := hn 0; omega⟩ ⟨0, by have := hn 1; omega⟩ ∉ S_even) ∧
  (mkPlanarIdx ⟨0, by have := hn 0; omega⟩ ⟨1, by have := hn 1; omega⟩ ∉ S_even) ∧
  (mkPlanarIdx ⟨n 0 - 1, by have := hn 0; omega⟩ ⟨n 1 - 1, by have := hn 1; omega⟩ ∈ S_odd) ∧
  (mkPlanarIdx ⟨n 0 - 2, by have := hn 0; omega⟩ ⟨n 1 - 1, by have := hn 1; omega⟩ ∉ S_odd) ∧
  (mkPlanarIdx ⟨n 0 - 1, by have := hn 0; omega⟩ ⟨n 1 - 2, by have := hn 1; omega⟩ ∉ S_odd)

/-- **Deterministic isolation bound in Theorem 6.13 (`L1828–1856`)**: when $n_0, n_1 \ge 3$,
`SatisfiesNoCorner hn ω` holds, and `IsIsolatingPairEvent hn (ω (2 * m)).1 (ω (2 * m + 1)).1`
holds at block `m` ($s = m + 1 \ge 1$), every prefix `v : StageWord ... 0 (2 * m)` extends to an
isolated vertex `vab` of $\mathcal{N}_{0, 2m+2}$, whence
`Nat.card (StageWord ... 0 (2 * m)) ≤ Module.finrank ℤ H_0(N_{0, 2m+2}; ℤ)`. -/
theorem finrank_orientedHomology_zero_ge_of_isolatingPair {n : Fin 2 → ℕ}
    (hn3 : ∀ r, 3 ≤ n r) {ω : ℕ → NonemptySubsets (CubeIndex n)} :
    let hn : ∀ r, 2 ≤ n r := fun r ↦ by have := hn3 r; omega
    SatisfiesNoCorner hn ω →
    ∀ m : ℕ, IsIsolatingPairEvent hn (ω (2 * m)).1 (ω (2 * m + 1)).1 →
      Nat.card (StageWord (fun s ↦ ↥(ω s).1) 0 (2 * m)) ≤
        Module.finrank ℤ
          (((fractalCubeNIFS hn ω).nerveComplex 0 (2 * m + 2)).toPreAbstractSimplicialComplex
            |>.OrientedHomology ℤ 0) := by
  intro hn hnc m hiso
  classical
  obtain ⟨ha_mem, h10_not, h01_not, hb_mem, hbL_not, hbD_not⟩ := hiso
  let Φ := fractalCubeNIFS hn ω
  have _ : ∀ s : ℕ, Nonempty ↥(ω s).1 := fun s ↦ (ω s).2.to_subtype
  have _ : ∀ s : ℕ, Finite ↥(ω s).1 := fun _ ↦ Set.toFinite _
  let aSub : ↥(ω (2 * m)).1 :=
    ⟨mkPlanarIdx ⟨0, by have := hn 0; omega⟩ ⟨0, by have := hn 1; omega⟩, ha_mem⟩
  let bSub : ↥(ω (2 * m + 1)).1 :=
    ⟨mkPlanarIdx ⟨n 0 - 1, by have := hn 0; omega⟩ ⟨n 1 - 1, by have := hn 1; omega⟩, hb_mem⟩
  let extWord (v : StageWord (fun s ↦ ↥(ω s).1) 0 (2 * m)) :
      StageWord (fun s ↦ ↥(ω s).1) 0 (2 * m + 2) :=
    stageWordSnoc (Nat.zero_le (2 * m + 1)) (stageWordSnoc (Nat.zero_le (2 * m)) v aSub) bSub
  have hext_inj : Function.Injective extWord := fun v₁ v₂ h ↦ by
    have h1 := congrArg (phiVertex (Nat.zero_le (2 * m + 1))) h
    dsimp only [extWord] at h1
    rw [phiVertex_stageWordSnoc, phiVertex_stageWordSnoc] at h1
    have h2 := congrArg (phiVertex (Nat.zero_le (2 * m))) h1
    rwa [phiVertex_stageWordSnoc, phiVertex_stageWordSnoc] at h2
  have hisolated : ∀ (v : StageWord (fun s ↦ ↥(ω s).1) 0 (2 * m))
      (w : StageWord (fun s ↦ ↥(ω s).1) 0 (2 * m + 2)),
      ({extWord v, w} : Finset _) ∈ Φ.nerveComplex 0 (2 * m + 2) → w = extWord v := by
    intro v w hpair
    by_contra hne
    rw [Φ.pair_mem_nerveComplex_iff] at hpair
    obtain ⟨r, hstep, heq_other⟩ :=
      subWordAdjacent_of_nonempty_inter_stagePiece hn hnc (Ne.symm hne) hpair
    let w1 := phiVertex (Nat.zero_le (2 * m + 1)) w
    let d_odd := lastCoord (Nat.zero_le (2 * m + 1)) w
    let w0 := phiVertex (Nat.zero_le (2 * m)) w1
    let d_even := lastCoord (Nat.zero_le (2 * m)) w1
    have hw_decomp : ∀ s : Fin 2,
        subWordCoordIndex s w =
          n s * (n s * subWordCoordIndex s w0 + (d_even.1 s : ℕ)) + (d_odd.1 s : ℕ) := fun s ↦ by
      have hw_eq := (stageWordSnoc_phiVertex_lastCoord (Nat.zero_le (2 * m + 1)) w).symm
      have hw1_eq := (stageWordSnoc_phiVertex_lastCoord (Nat.zero_le (2 * m)) w1).symm
      conv_lhs => rw [hw_eq, subWordCoordIndex_stageWordSnoc hn]
      change n s * subWordCoordIndex s w1 + (d_odd.1 s : ℕ) = _
      rw [hw1_eq, subWordCoordIndex_stageWordSnoc hn]
    have hv_idx0 : subWordCoordIndex 0 (extWord v) =
        n 0 * (n 0 * subWordCoordIndex 0 v) + (n 0 - 1) := by
      dsimp only [extWord, aSub, bSub]
      rw [subWordCoordIndex_stageWordSnoc hn, subWordCoordIndex_stageWordSnoc hn]
      simp
    have hv_idx1 : subWordCoordIndex 1 (extWord v) =
        n 1 * (n 1 * subWordCoordIndex 1 v) + (n 1 - 1) := by
      dsimp only [extWord, aSub, bSub]
      rw [subWordCoordIndex_stageWordSnoc hn, subWordCoordIndex_stageWordSnoc hn]
      simp
    have hn0_3 := hn3 0; have hn1_3 := hn3 1
    have hd_even0 := (d_even.1 0).2; have hd_even1 := (d_even.1 1).2
    have hd_odd0 := (d_odd.1 0).2; have hd_odd1 := (d_odd.1 1).2
    rcases fin2_eq_zero_or_one r with rfl | rfl
    · have h1_eq := heq_other 1 (by decide)
      rw [hv_idx1, hw_decomp 1] at h1_eq
      have hodd1 : (d_odd.1 1 : ℕ) = n 1 - 1 := by
        have hm1 := congrArg (· % n 1) h1_eq
        rw [Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega : n 1 - 1 < n 1), Nat.mod_eq_of_lt hd_odd1] at hm1
        exact hm1.symm
      have hq1 :
          n 1 * subWordCoordIndex 1 v = n 1 * subWordCoordIndex 1 w0 + (d_even.1 1 : ℕ) := by
        have hd1 := congrArg (· / n 1) h1_eq
        rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
          Nat.div_eq_zero_iff.mpr (Or.inr (by omega)),
          Nat.div_eq_zero_iff.mpr (Or.inr hd_odd1)] at hd1
        omega
      have heven1 : (d_even.1 1 : ℕ) = 0 := by
        have hm := congrArg (· % n 1) hq1
        rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_even1] at hm
        exact hm.symm
      rcases hstep with hplus | hminus
      · rw [hv_idx0, hw_decomp 0] at hplus
        have hrw : n 0 * (n 0 * subWordCoordIndex 0 v) + (n 0 - 1) + 1 =
            n 0 * (n 0 * subWordCoordIndex 0 v + 1) + 0 := by
          have : (n 0 - 1) + 1 = n 0 := by omega
          nlinarith
        rw [hrw] at hplus
        have hq0 : n 0 * subWordCoordIndex 0 v + 1 =
            n 0 * subWordCoordIndex 0 w0 + (d_even.1 0 : ℕ) := by
          have hd0 := congrArg (· / n 0) hplus
          rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_zero_iff.mpr (Or.inr (by omega)),
            Nat.div_eq_zero_iff.mpr (Or.inr hd_odd0)] at hd0
          omega
        have heven0 : (d_even.1 0 : ℕ) = 1 := by
          have hm := congrArg (· % n 0) hq0
          rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < n 0),
            Nat.mod_eq_of_lt hd_even0] at hm
          exact hm.symm
        have hd_eq : d_even.1 = mkPlanarIdx ⟨1, by omega⟩ ⟨0, by omega⟩ := funext fun s ↦ by
          fin_cases s <;> exact Fin.ext (by assumption)
        exact h10_not (hd_eq ▸ d_even.2)
      · rw [hv_idx0, hw_decomp 0] at hminus
        have hrw : n 0 * (n 0 * subWordCoordIndex 0 v) + (n 0 - 1) =
            (n 0 * (n 0 * subWordCoordIndex 0 v) + (n 0 - 2)) + 1 := by omega
        rw [hrw] at hminus
        have hminus' : n 0 * (n 0 * subWordCoordIndex 0 w0 + (d_even.1 0 : ℕ)) + (d_odd.1 0 : ℕ) =
            n 0 * (n 0 * subWordCoordIndex 0 v) + (n 0 - 2) := by omega
        have hodd0 : (d_odd.1 0 : ℕ) = n 0 - 2 := by
          have hm := congrArg (· % n 0) hminus'
          rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_odd0,
            Nat.mod_eq_of_lt (by omega : n 0 - 2 < n 0)] at hm
          exact hm
        have hd_eq : d_odd.1 = mkPlanarIdx ⟨n 0 - 2, by omega⟩ ⟨n 1 - 1, by omega⟩ :=
          funext fun s ↦ by fin_cases s <;> exact Fin.ext (by assumption)
        exact hbL_not (hd_eq ▸ d_odd.2)
    · have h0_eq := heq_other 0 (by decide)
      rw [hv_idx0, hw_decomp 0] at h0_eq
      have hodd0 : (d_odd.1 0 : ℕ) = n 0 - 1 := by
        have hm0 := congrArg (· % n 0) h0_eq
        rw [Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega : n 0 - 1 < n 0), Nat.mod_eq_of_lt hd_odd0] at hm0
        exact hm0.symm
      have hq0 :
          n 0 * subWordCoordIndex 0 v = n 0 * subWordCoordIndex 0 w0 + (d_even.1 0 : ℕ) := by
        have hd0 := congrArg (· / n 0) h0_eq
        rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
          Nat.div_eq_zero_iff.mpr (Or.inr (by omega)),
          Nat.div_eq_zero_iff.mpr (Or.inr hd_odd0)] at hd0
        omega
      have heven0 : (d_even.1 0 : ℕ) = 0 := by
        have hm := congrArg (· % n 0) hq0
        rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_even0] at hm
        exact hm.symm
      rcases hstep with hplus | hminus
      · rw [hv_idx1, hw_decomp 1] at hplus
        have hrw : n 1 * (n 1 * subWordCoordIndex 1 v) + (n 1 - 1) + 1 =
            n 1 * (n 1 * subWordCoordIndex 1 v + 1) + 0 := by
          have : (n 1 - 1) + 1 = n 1 := by omega
          nlinarith
        rw [hrw] at hplus
        have hq1 : n 1 * subWordCoordIndex 1 v + 1 =
            n 1 * subWordCoordIndex 1 w0 + (d_even.1 1 : ℕ) := by
          have hd1 := congrArg (· / n 1) hplus
          rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_zero_iff.mpr (Or.inr (by omega)),
            Nat.div_eq_zero_iff.mpr (Or.inr hd_odd1)] at hd1
          omega
        have heven1 : (d_even.1 1 : ℕ) = 1 := by
          have hm := congrArg (· % n 1) hq1
          rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < n 1),
            Nat.mod_eq_of_lt hd_even1] at hm
          exact hm.symm
        have hd_eq : d_even.1 = mkPlanarIdx ⟨0, by omega⟩ ⟨1, by omega⟩ := funext fun s ↦ by
          fin_cases s <;> exact Fin.ext (by assumption)
        exact h01_not (hd_eq ▸ d_even.2)
      · rw [hv_idx1, hw_decomp 1] at hminus
        have hrw : n 1 * (n 1 * subWordCoordIndex 1 v) + (n 1 - 1) =
            (n 1 * (n 1 * subWordCoordIndex 1 v) + (n 1 - 2)) + 1 := by omega
        rw [hrw] at hminus
        have hminus' : n 1 * (n 1 * subWordCoordIndex 1 w0 + (d_even.1 1 : ℕ)) + (d_odd.1 1 : ℕ) =
            n 1 * (n 1 * subWordCoordIndex 1 v) + (n 1 - 2) := by omega
        have hodd1 : (d_odd.1 1 : ℕ) = n 1 - 2 := by
          have hm := congrArg (· % n 1) hminus'
          rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_odd1,
            Nat.mod_eq_of_lt (by omega : n 1 - 2 < n 1)] at hm
          exact hm
        have hd_eq : d_odd.1 = mkPlanarIdx ⟨n 0 - 1, by omega⟩ ⟨n 1 - 2, by omega⟩ :=
          funext fun s ↦ by fin_cases s <;> exact Fin.ext (by assumption)
        exact hbD_not (hd_eq ▸ d_odd.2)
  classical
  have hcomp_inj : Function.Injective
      (fun v : StageWord (fun s ↦ ↥(ω s).1) 0 (2 * m) ↦
        Φ.nerveComponentOf 0 (2 * m + 2) (extWord v)) := by
    intro v₁ v₂ hc
    dsimp only at hc
    rw [Φ.nerveComponentOf_def, Φ.nerveComponentOf_def, simplicialComponents_mk_eq_iff,
      edgePathRel_def, Φ.nerveVertex_def, Φ.nerveVertex_def] at hc
    have hpath_eq : ∀ u : (Φ.nerveComplex 0 (2 * m + 2)).toPreAbstractSimplicialComplex.vertices,
        Relation.ReflTransGen
          (fun p q : (Φ.nerveComplex 0 (2 * m + 2)).toPreAbstractSimplicialComplex.vertices ↦
            ({p.1, q.1} : Finset _) ∈
              (Φ.nerveComplex 0 (2 * m + 2)).toPreAbstractSimplicialComplex)
          ⟨extWord v₁, (Φ.nerveComplex 0 (2 * m + 2)).singleton_mem _⟩ u →
        u.1 = extWord v₁ := by
      intro u hpath
      induction hpath with
      | refl => rfl
      | @tail a b _ hab ih =>
        rw [ih] at hab
        exact hisolated v₁ b.1 hab
    exact hext_inj (hpath_eq _ hc).symm
  have _ : Finite (StageWord (fun s ↦ ↥(ω s).1) 0 (2 * m + 2)) :=
    inferInstanceAs (Finite (∀ r : Fin (2 * m + 2 - 0), ↥(ω (0 + r.1)).1))
  have _ : Finite (Φ.nerveComplex 0 (2 * m + 2)).toPreAbstractSimplicialComplex.vertices :=
    Set.toFinite _
  let K := (Φ.nerveComplex 0 (2 * m + 2)).toPreAbstractSimplicialComplex
  have _ : Finite K.SimplicialComponents := inferInstance
  let _ : Fintype K.SimplicialComponents := Fintype.ofFinite _
  have hfinrank : Module.finrank ℤ (K.OrientedHomology ℤ 0) = Nat.card K.SimplicialComponents := by
    rw [(K.orientedHomologyZeroEquiv ℤ).finrank_eq, Module.finrank_finsupp_self,
      Nat.card_eq_fintype_card]
  rw [hfinrank]
  exact Nat.card_le_card_of_injective _ hcomp_inj

/-! ### 4. Lemma 6.15 (`lem:H1surjSquare`): surjectivity of $\phi_* : H_1(\mathcal{N}_{j,k+1}) \to
H_1(\mathcal{N}_{j,k})$ -/

private lemma exists_chain_connecting_edgePathRel_suffix
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {I : ℕ → Type*} (Φ : NonautonomousIFS X I) [∀ r, Nonempty (I r)] [∀ r, DecidableEq (I r)]
    {j k : ℕ} (hjk : j ≤ k) (G : Type*) [AddCommGroup G]
    (u : StageWord I j k) (w₀ w : StageWord I k (k + 1))
    (hed : (Φ.nerveComplex k (k + 1)).toPreAbstractSimplicialComplex.EdgePathRel
      ⟨w₀, ((Φ.nerveComplex k (k + 1)).singleton_mem w₀)⟩
      ⟨w, ((Φ.nerveComplex k (k + 1)).singleton_mem w)⟩)
    (g : G) :
    ∃ τ : (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex.OrientedChain G 1,
      orientedChainMap (Φ.nerveProj hjk) G 1 τ = 0 ∧
      (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex.orientedBoundary G 0 τ =
        (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex.orientedSimplexChain G
          (OrderedSimplex.ofVertex ⟨xiVertex hjk (Nat.le_succ k) u w,
            ((Φ.nerveComplex j (k + 1)).singleton_mem _)⟩) g -
        (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex.orientedSimplexChain G
          (OrderedSimplex.ofVertex ⟨xiVertex hjk (Nat.le_succ k) u w₀,
            ((Φ.nerveComplex j (k + 1)).singleton_mem _)⟩) g := by
  let Nstep := (Φ.nerveComplex k (k + 1)).toPreAbstractSimplicialComplex
  let Ntop := (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex
  let Nbot := (Φ.nerveComplex j k).toPreAbstractSimplicialComplex
  let sw : Nstep.OrderedSimplex 0 :=
    OrderedSimplex.ofVertex ⟨w, ((Φ.nerveComplex k (k + 1)).singleton_mem w)⟩
  let sw₀ : Nstep.OrderedSimplex 0 :=
    OrderedSimplex.ofVertex ⟨w₀, ((Φ.nerveComplex k (k + 1)).singleton_mem w₀)⟩
  have hcomp_eq : (Quot.mk Nstep.EdgePathRel
      ⟨w, ((Φ.nerveComplex k (k + 1)).singleton_mem w)⟩ : Nstep.SimplicialComponents) =
      Quot.mk Nstep.EdgePathRel
        ⟨w₀, ((Φ.nerveComplex k (k + 1)).singleton_mem w₀)⟩ :=
    simplicialComponents_mk_eq_iff.mpr (edgePathRel_symm hed)
  have hzero_eq : (Submodule.Quotient.mk
      ⟨Nstep.orientedSimplexChain G sw g, LinearMap.mem_ker.mpr rfl⟩ :
        Nstep.OrientedHomology G 0) =
      Submodule.Quotient.mk ⟨Nstep.orientedSimplexChain G sw₀ g, LinearMap.mem_ker.mpr rfl⟩ := by
    apply (Nstep.orientedHomologyZeroEquiv G).injective
    rw [Nstep.orientedHomologyZeroEquiv_mk_orientedSimplexChain G sw g,
      Nstep.orientedHomologyZeroEquiv_mk_orientedSimplexChain G sw₀ g]
    change Finsupp.single _ g = Finsupp.single _ g
    have hsw : (⟨sw 0, sw.apply_mem_vertices 0⟩ : Nstep.vertices) =
        ⟨w, (Φ.nerveComplex k (k + 1)).singleton_mem w⟩ := Subtype.ext (by simp [sw])
    have hsw₀ : (⟨sw₀ 0, sw₀.apply_mem_vertices 0⟩ : Nstep.vertices) =
        ⟨w₀, (Φ.nerveComplex k (k + 1)).singleton_mem w₀⟩ := Subtype.ext (by simp [sw₀])
    rw [hsw, hsw₀, hcomp_eq]
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, LinearMap.mem_range] at hzero_eq
  rcases hzero_eq with ⟨γ, hγ⟩
  have hγ' : Nstep.orientedBoundary G 0 γ =
      Nstep.orientedSimplexChain G sw g - Nstep.orientedSimplexChain G sw₀ g := hγ
  let ξ := Φ.xiSimplicialMap hjk (Nat.le_succ k) u
  refine ⟨orientedChainMap ξ G 1 γ, ?_, ?_⟩
  · rw [← LinearMap.comp_apply, ← orientedChainMap_comp]
    have hconst : (Φ.nerveProj hjk).comp ξ =
        SimplicialMap.const Nstep Nbot u ((Φ.nerveComplex j k).singleton_mem u) := by
      refine DFunLike.ext _ _ fun v ↦ ?_
      simp only [ξ, SimplicialMap.comp_apply, Φ.nerveProj_apply, Φ.xiSimplicialMap_apply,
        SimplicialMap.const_apply]
      conv_lhs => rw [← (stageWordOneEquiv I k).symm_apply_apply v, stageWordOneEquiv_symm_apply]
      rw [← stageWordSnoc_def, phiVertex_stageWordSnoc]
    rw [hconst, orientedChainMap_const_succ, LinearMap.zero_apply]
  · have hcomm := LinearMap.congr_fun (orientedBoundary_comp_orientedChainMap ξ G 0) γ
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm, hγ', map_sub, orientedChainMap_orientedSimplexChain,
      orientedChainMap_orientedSimplexChain]
    have hc₁ : ξ ∘ ⇑sw = ⇑(OrderedSimplex.ofVertex
        (⟨xiVertex hjk (Nat.le_succ k) u w,
          ((Φ.nerveComplex j (k + 1)).singleton_mem _)⟩ : Ntop.vertices)) := by
      ext i; rw [Fin.eq_zero i]; simp [ξ, sw]
    have hc₂ : ξ ∘ ⇑sw₀ = ⇑(OrderedSimplex.ofVertex
        (⟨xiVertex hjk (Nat.le_succ k) u w₀,
          ((Φ.nerveComplex j (k + 1)).singleton_mem _)⟩ : Ntop.vertices)) := by
      ext i; rw [Fin.eq_zero i]; simp [ξ, sw₀]
    rw [hc₁, hc₂, Ntop.orientedTupleChain_coe_orderedSimplex,
      Ntop.orientedTupleChain_coe_orderedSimplex]

private lemma exists_full_row_and_col_planar {n : Fin 2 → ℕ} {S : Set (CubeIndex n)}
    (hcard : ((Set.univ : Set (CubeIndex n)) \ S).ncard < min (n 0) (n 1)) :
    (∃ y₀ : Fin (n 1), ∀ x : Fin (n 0), mkPlanarIdx x y₀ ∈ S) ∧
    (∃ x₀ : Fin (n 0), ∀ y : Fin (n 1), mkPlanarIdx x₀ y ∈ S) := by
  classical
  have hlt0 : ((Set.univ : Set (CubeIndex n)) \ S).ncard < n 0 :=
    lt_of_lt_of_le hcard (min_le_left _ _)
  have hlt1 : ((Set.univ : Set (CubeIndex n)) \ S).ncard < n 1 :=
    lt_of_lt_of_le hcard (min_le_right _ _)
  let C := (Set.univ : Set (CubeIndex n)) \ S
  constructor
  · by_contra hno_row
    push Not at hno_row
    choose fx hfx using hno_row
    let g : Fin (n 1) → CubeIndex n := fun y ↦ mkPlanarIdx (fx y) y
    have hg_inj : Function.Injective g := fun y₁ y₂ h ↦ congrFun h 1
    have hg_sub : Set.range g ⊆ C := by
      rintro _ ⟨y, rfl⟩; exact ⟨Set.mem_univ _, hfx y⟩
    have hcard_range : (Set.range g).ncard = n 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hg_inj, Set.ncard_univ, Nat.card_fin]
    have hle := Set.ncard_le_ncard hg_sub (Set.toFinite C)
    rw [hcard_range] at hle
    dsimp only [C] at hle
    omega
  · by_contra hno_col
    push Not at hno_col
    choose fy hfy using hno_col
    let g : Fin (n 0) → CubeIndex n := fun x ↦ mkPlanarIdx x (fy x)
    have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ congrFun h 0
    have hg_sub : Set.range g ⊆ C := by
      rintro _ ⟨x, rfl⟩; exact ⟨Set.mem_univ _, hfy x⟩
    have hcard_range : (Set.range g).ncard = n 0 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hg_inj, Set.ncard_univ, Nat.card_fin]
    have hle := Set.ncard_le_ncard hg_sub (Set.toFinite C)
    rw [hcard_range] at hle
    dsimp only [C] at hle
    omega

private lemma prod_erase_fin2 (n : Fin 2 → ℕ) :
    (∏ ℓ ∈ Finset.univ.erase (0 : Fin 2), n ℓ) = n 1 ∧
    (∏ ℓ ∈ Finset.univ.erase (1 : Fin 2), n ℓ) = n 0 := by
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [he0, he1, Finset.prod_singleton, Finset.prod_singleton]
  exact ⟨rfl, rfl⟩

private lemma exists_good_lift_planar {n : Fin 2 → ℕ}
    (hn : ∀ r, 2 ≤ n r) {ω : ℕ → NonemptySubsets (CubeIndex n)}
    [∀ s, DecidableEq ↥(ω s).1]
    (hcard : ∀ s : ℕ, ((Set.univ : Set (CubeIndex n)) \ (ω s).1).ncard < min (n 0) (n 1))
    (hnc : SatisfiesNoCorner hn ω) {j k : ℕ} (hjk : j ≤ k) :
    ∃ w₀ : StageWord (fun s ↦ ↥(ω s).1) k (k + 1),
      ∀ {u₀ u₁ : StageWord (fun s ↦ ↥(ω s).1) j k},
        u₀ ≠ u₁ → ({u₀, u₁} : Finset _) ∈ (fractalCubeNIFS hn ω).nerveComplex j k →
        ∃ (w'₀ w'₁ : StageWord (fun s ↦ ↥(ω s).1) k (k + 1)),
          ({xiVertex hjk (Nat.le_succ k) u₀ w'₀,
            xiVertex hjk (Nat.le_succ k) u₁ w'₁} : Finset _) ∈
            (fractalCubeNIFS hn ω).nerveComplex j (k + 1) ∧
          ((fractalCubeNIFS hn ω).nerveComplex k (k + 1)).toPreAbstractSimplicialComplex.EdgePathRel
            ⟨w₀, ((fractalCubeNIFS hn ω).nerveComplex k (k + 1)).singleton_mem w₀⟩
            ⟨w'₀, ((fractalCubeNIFS hn ω).nerveComplex k (k + 1)).singleton_mem w'₀⟩ ∧
          ((fractalCubeNIFS hn ω).nerveComplex k (k + 1)).toPreAbstractSimplicialComplex.EdgePathRel
            ⟨w₀, ((fractalCubeNIFS hn ω).nerveComplex k (k + 1)).singleton_mem w₀⟩
            ⟨w'₁, ((fractalCubeNIFS hn ω).nerveComplex k (k + 1)).singleton_mem w'₁⟩ := by
  let Φ := fractalCubeNIFS hn ω
  obtain ⟨⟨yStar, hyStar⟩, ⟨xStar, hxStar⟩⟩ := exists_full_row_and_col_planar (hcard k)
  obtain ⟨hprod0, hprod1⟩ := prod_erase_fin2 n
  obtain ⟨pH, hpH⟩ := exists_coreLine_subset_fractalCubeLimitSet hn
    (ω := fun s ↦ ω (k + 1 + s)) 0
    (fun s ↦ by rw [hprod0]; exact lt_of_lt_of_le (hcard (k + 1 + s)) (min_le_right _ _))
  obtain ⟨pV, hpV⟩ := exists_coreLine_subset_fractalCubeLimitSet hn
    (ω := fun s ↦ ω (k + 1 + s)) 1
    (fun s ↦ by rw [hprod1]; exact lt_of_lt_of_le (hcard (k + 1 + s)) (min_le_left _ _))
  have hshift := shiftedLimitSet_fractalCubeNIFS_eq hn ω (k + 1)
  have hadj_nerve : ∀ {a b : ↥(ω k).1}, CubeAdjacent a.1 b.1 →
      ({stageWordSingle (I := fun s ↦ ↥(ω s).1) k a,
        stageWordSingle (I := fun s ↦ ↥(ω s).1) k b} : Finset _) ∈ Φ.nerveComplex k (k + 1) := by
    intro a b hab
    rw [Φ.pair_mem_nerveComplex_iff, Φ.stagePiece_def, Φ.stagePiece_def,
      Φ.stageMap_stageWordSingle, Φ.stageMap_stageWordSingle]
    dsimp only [Φ]
    rw [fractalCubeNIFS_map, fractalCubeNIFS_map]
    obtain ⟨r, hstep, heq_other⟩ := hab
    rcases fin2_eq_zero_or_one r with rfl | rfl
    · let z0 : UnitCube 2 := Function.update pH 0 ⟨0, by norm_num⟩
      let z1 : UnitCube 2 := Function.update pH 0 ⟨1, by norm_num⟩
      have hz0 : z0 ∈ Φ.shiftedLimitSet (k + 1) := by
        rw [hshift]; exact hpH fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
      have hz1 : z1 ∈ Φ.shiftedLimitSet (k + 1) := by
        rw [hshift]; exact hpH fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
      have heq1 := heq_other 1 (by decide)
      rcases hstep with h1 | h2
      · refine ⟨fractalCubeMap n a.1 z1, ⟨z1, hz1, rfl⟩, ⟨z0, hz0, funext fun s ↦ ?_⟩⟩
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · apply Subtype.ext; simp only [coe_fractalCubeMap_apply, z1, z0, Function.update_self]
          have h1' : (b.1 0 : ℝ) = (a.1 0 : ℝ) + 1 := by exact_mod_cast h1.symm
          rw [h1']; ring
        · simp [fractalCubeMap_apply, z1, z0, heq1]
      · refine ⟨fractalCubeMap n b.1 z1, ⟨z0, hz0, funext fun s ↦ ?_⟩, ⟨z1, hz1, rfl⟩⟩
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · apply Subtype.ext; simp only [coe_fractalCubeMap_apply, z1, z0, Function.update_self]
          have h2' : (a.1 0 : ℝ) = (b.1 0 : ℝ) + 1 := by exact_mod_cast h2.symm
          rw [h2']; ring
        · simp [fractalCubeMap_apply, z1, z0, heq1]
    · let z0 : UnitCube 2 := Function.update pV 1 ⟨0, by norm_num⟩
      let z1 : UnitCube 2 := Function.update pV 1 ⟨1, by norm_num⟩
      have hz0 : z0 ∈ Φ.shiftedLimitSet (k + 1) := by
        rw [hshift]; exact hpV fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
      have hz1 : z1 ∈ Φ.shiftedLimitSet (k + 1) := by
        rw [hshift]; exact hpV fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
      have heq0 := heq_other 0 (by decide)
      rcases hstep with h1 | h2
      · refine ⟨fractalCubeMap n a.1 z1, ⟨z1, hz1, rfl⟩, ⟨z0, hz0, funext fun s ↦ ?_⟩⟩
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · simp [fractalCubeMap_apply, z1, z0, heq0]
        · apply Subtype.ext; simp only [coe_fractalCubeMap_apply, z1, z0, Function.update_self]
          have h1' : (b.1 1 : ℝ) = (a.1 1 : ℝ) + 1 := by exact_mod_cast h1.symm
          rw [h1']; ring
      · refine ⟨fractalCubeMap n b.1 z1, ⟨z0, hz0, funext fun s ↦ ?_⟩, ⟨z1, hz1, rfl⟩⟩
        rcases fin2_eq_zero_or_one s with rfl | rfl
        · simp [fractalCubeMap_apply, z1, z0, heq0]
        · apply Subtype.ext; simp only [coe_fractalCubeMap_apply, z1, z0, Function.update_self]
          have h2' : (a.1 1 : ℝ) = (b.1 1 : ℝ) + 1 := by exact_mod_cast h2.symm
          rw [h2']; ring
  let Nstep := (Φ.nerveComplex k (k + 1)).toPreAbstractSimplicialComplex
  let rowVert (x : Fin (n 0)) : Nstep.vertices :=
    ⟨stageWordSingle (I := fun s ↦ ↥(ω s).1) k ⟨mkPlanarIdx x yStar, hyStar x⟩,
      ((Φ.nerveComplex k (k + 1)).singleton_mem _)⟩
  let colVert (y : Fin (n 1)) : Nstep.vertices :=
    ⟨stageWordSingle (I := fun s ↦ ↥(ω s).1) k ⟨mkPlanarIdx xStar y, hxStar y⟩,
      ((Φ.nerveComplex k (k + 1)).singleton_mem _)⟩
  have hrow_chain : ∀ (m : ℕ) (hm : m < n 0),
      Nstep.EdgePathRel (rowVert ⟨0, by have := hn 0; omega⟩) (rowVert ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact edgePathRel_refl _
    | succ m ih =>
      intro hm
      refine edgePathRel_trans (ih (by omega)) (edgePathRel_pair ?_)
      refine hadj_nerve ⟨0, Or.inl rfl, fun s hs ↦ ?_⟩
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · exact (hs rfl).elim
      · rfl
  have hcol_chain : ∀ (m : ℕ) (hm : m < n 1),
      Nstep.EdgePathRel (colVert ⟨0, by have := hn 1; omega⟩) (colVert ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact edgePathRel_refl _
    | succ m ih =>
      intro hm
      refine edgePathRel_trans (ih (by omega)) (edgePathRel_pair ?_)
      refine hadj_nerve ⟨1, Or.inl rfl, fun s hs ↦ ?_⟩
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · rfl
      · exact (hs rfl).elim
  let vCross : Nstep.vertices := rowVert xStar
  have hvCross_col : vCross = colVert yStar := Subtype.ext rfl
  have hrow_to_w₀ : ∀ x : Fin (n 0), Nstep.EdgePathRel vCross (rowVert x) := fun x ↦
    edgePathRel_trans (edgePathRel_symm (hrow_chain xStar.1 xStar.2)) (hrow_chain x.1 x.2)
  have hcol_to_w₀ : ∀ y : Fin (n 1), Nstep.EdgePathRel vCross (colVert y) := fun y ↦ by
    rw [hvCross_col]
    exact edgePathRel_trans (edgePathRel_symm (hcol_chain yStar.1 yStar.2)) (hcol_chain y.1 y.2)
  refine ⟨vCross.1, fun {u₀ u₁} hu_ne hpair_mem ↦ ?_⟩
  have hinter := Φ.pair_mem_nerveComplex_iff.mp hpair_mem
  obtain ⟨r, hstep, heq_other⟩ := subWordAdjacent_of_nonempty_inter_stagePiece hn hnc hu_ne hinter
  rcases fin2_eq_zero_or_one r with rfl | rfl
  · have heq1 := heq_other 1 (by decide)
    let iL : ↥(ω k).1 := ⟨mkPlanarIdx ⟨n 0 - 1, by have := hn 0; omega⟩ yStar, hyStar _⟩
    let iR : ↥(ω k).1 := ⟨mkPlanarIdx ⟨0, by have := hn 0; omega⟩ yStar, hyStar _⟩
    let z0 : UnitCube 2 := Function.update pH 0 ⟨0, by norm_num⟩
    let z1 : UnitCube 2 := Function.update pH 0 ⟨1, by norm_num⟩
    have hz0 : z0 ∈ Φ.shiftedLimitSet (k + 1) := by
      rw [hshift]; exact hpH fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
    have hz1 : z1 ∈ Φ.shiftedLimitSet (k + 1) := by
      rw [hshift]; exact hpH fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
    rcases hstep with h1 | h2
    · refine ⟨stageWordSingle (I := fun s ↦ ↥(ω s).1) k iL,
        stageWordSingle (I := fun s ↦ ↥(ω s).1) k iR, ?_,
        hrow_to_w₀ ⟨n 0 - 1, by have := hn 0; omega⟩,
        hrow_to_w₀ ⟨0, by have := hn 0; omega⟩⟩
      rw [Φ.pair_mem_nerveComplex_iff, Φ.stagePiece_def, Φ.stagePiece_def]
      refine ⟨Φ.stageMap (xiVertex hjk (Nat.le_succ k) u₀
        (stageWordSingle (I := fun s ↦ ↥(ω s).1) k iL)) z1,
        ⟨z1, hz1, rfl⟩, ⟨z0, hz0, funext fun s ↦ Subtype.ext ?_⟩⟩
      rw [coe_stageMap_fractalCubeNIFS_apply hn ω, coe_stageMap_fractalCubeNIFS_apply hn ω,
        subWordCoordIndex_xiVertex hn, subWordCoordIndex_xiVertex hn]
      simp only [subWordCoordIndex_stageWordSingle hn, show k + 1 - k = 1 by omega, pow_one]
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · dsimp only [z0, z1, iL, iR]; simp only [Function.update_self, mkPlanarIdx_zero]
        have hsub : ((n 0 - 1 : ℕ) : ℝ) + 1 = (n 0 : ℝ) := by
          have := hn 0; exact_mod_cast (show (n 0 - 1) + 1 = n 0 by omega)
        have h1' : (subWordCoordIndex 0 u₁ : ℝ) = (subWordCoordIndex 0 u₀ : ℝ) + 1 := by
          exact_mod_cast h1.symm
        push_cast; rw [h1']; congr 1; nlinarith [hsub]
      · dsimp only [z0, z1, iL, iR]
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Function.update_of_ne hne10, mkPlanarIdx_one]
        rw [heq1]
    · refine ⟨stageWordSingle (I := fun s ↦ ↥(ω s).1) k iR,
        stageWordSingle (I := fun s ↦ ↥(ω s).1) k iL, ?_,
        hrow_to_w₀ ⟨0, by have := hn 0; omega⟩,
        hrow_to_w₀ ⟨n 0 - 1, by have := hn 0; omega⟩⟩
      rw [Φ.pair_mem_nerveComplex_iff, Φ.stagePiece_def, Φ.stagePiece_def]
      refine ⟨Φ.stageMap (xiVertex hjk (Nat.le_succ k) u₁
        (stageWordSingle (I := fun s ↦ ↥(ω s).1) k iL)) z1,
        ⟨z0, hz0, funext fun s ↦ Subtype.ext ?_⟩, ⟨z1, hz1, rfl⟩⟩
      rw [coe_stageMap_fractalCubeNIFS_apply hn ω, coe_stageMap_fractalCubeNIFS_apply hn ω,
        subWordCoordIndex_xiVertex hn, subWordCoordIndex_xiVertex hn]
      simp only [subWordCoordIndex_stageWordSingle hn, show k + 1 - k = 1 by omega, pow_one]
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · dsimp only [z0, z1, iL, iR]; simp only [Function.update_self, mkPlanarIdx_zero]
        have hsub : ((n 0 - 1 : ℕ) : ℝ) + 1 = (n 0 : ℝ) := by
          have := hn 0; exact_mod_cast (show (n 0 - 1) + 1 = n 0 by omega)
        have h2' : (subWordCoordIndex 0 u₀ : ℝ) = (subWordCoordIndex 0 u₁ : ℝ) + 1 := by
          exact_mod_cast h2.symm
        push_cast; rw [h2']; congr 1; nlinarith [hsub]
      · dsimp only [z0, z1, iL, iR]
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Function.update_of_ne hne10, mkPlanarIdx_one]
        rw [heq1]
  · have heq0 := heq_other 0 (by decide)
    let iD : ↥(ω k).1 := ⟨mkPlanarIdx xStar ⟨n 1 - 1, by have := hn 1; omega⟩, hxStar _⟩
    let iU : ↥(ω k).1 := ⟨mkPlanarIdx xStar ⟨0, by have := hn 1; omega⟩, hxStar _⟩
    let z0 : UnitCube 2 := Function.update pV 1 ⟨0, by norm_num⟩
    let z1 : UnitCube 2 := Function.update pV 1 ⟨1, by norm_num⟩
    have hz0 : z0 ∈ Φ.shiftedLimitSet (k + 1) := by
      rw [hshift]; exact hpV fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
    have hz1 : z1 ∈ Φ.shiftedLimitSet (k + 1) := by
      rw [hshift]; exact hpV fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
    rcases hstep with h1 | h2
    · refine ⟨stageWordSingle (I := fun s ↦ ↥(ω s).1) k iD,
        stageWordSingle (I := fun s ↦ ↥(ω s).1) k iU, ?_,
        hcol_to_w₀ ⟨n 1 - 1, by have := hn 1; omega⟩,
        hcol_to_w₀ ⟨0, by have := hn 1; omega⟩⟩
      rw [Φ.pair_mem_nerveComplex_iff, Φ.stagePiece_def, Φ.stagePiece_def]
      refine ⟨Φ.stageMap (xiVertex hjk (Nat.le_succ k) u₀
        (stageWordSingle (I := fun s ↦ ↥(ω s).1) k iD)) z1,
        ⟨z1, hz1, rfl⟩, ⟨z0, hz0, funext fun s ↦ Subtype.ext ?_⟩⟩
      rw [coe_stageMap_fractalCubeNIFS_apply hn ω, coe_stageMap_fractalCubeNIFS_apply hn ω,
        subWordCoordIndex_xiVertex hn, subWordCoordIndex_xiVertex hn]
      simp only [subWordCoordIndex_stageWordSingle hn, show k + 1 - k = 1 by omega, pow_one]
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · dsimp only [z0, z1, iD, iU]
        have hne01 : (0 : Fin 2) ≠ 1 := by decide
        simp only [Function.update_of_ne hne01, mkPlanarIdx_zero]
        rw [heq0]
      · dsimp only [z0, z1, iD, iU]
        simp only [Function.update_self, mkPlanarIdx_one]
        have hsub : ((n 1 - 1 : ℕ) : ℝ) + 1 = (n 1 : ℝ) := by
          have := hn 1; exact_mod_cast (show (n 1 - 1) + 1 = n 1 by omega)
        have h1' : (subWordCoordIndex 1 u₁ : ℝ) = (subWordCoordIndex 1 u₀ : ℝ) + 1 := by
          exact_mod_cast h1.symm
        push_cast; rw [h1']; congr 1; nlinarith [hsub]
    · refine ⟨stageWordSingle (I := fun s ↦ ↥(ω s).1) k iU,
        stageWordSingle (I := fun s ↦ ↥(ω s).1) k iD, ?_,
        hcol_to_w₀ ⟨0, by have := hn 1; omega⟩,
        hcol_to_w₀ ⟨n 1 - 1, by have := hn 1; omega⟩⟩
      rw [Φ.pair_mem_nerveComplex_iff, Φ.stagePiece_def, Φ.stagePiece_def]
      refine ⟨Φ.stageMap (xiVertex hjk (Nat.le_succ k) u₁
        (stageWordSingle (I := fun s ↦ ↥(ω s).1) k iD)) z1,
        ⟨z0, hz0, funext fun s ↦ Subtype.ext ?_⟩, ⟨z1, hz1, rfl⟩⟩
      rw [coe_stageMap_fractalCubeNIFS_apply hn ω, coe_stageMap_fractalCubeNIFS_apply hn ω,
        subWordCoordIndex_xiVertex hn, subWordCoordIndex_xiVertex hn]
      simp only [subWordCoordIndex_stageWordSingle hn, show k + 1 - k = 1 by omega, pow_one]
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · dsimp only [z0, z1, iD, iU]
        have hne01 : (0 : Fin 2) ≠ 1 := by decide
        simp only [Function.update_of_ne hne01, mkPlanarIdx_zero]
        rw [heq0]
      · dsimp only [z0, z1, iD, iU]
        simp only [Function.update_self, mkPlanarIdx_one]
        have hsub : ((n 1 - 1 : ℕ) : ℝ) + 1 = (n 1 : ℝ) := by
          have := hn 1; exact_mod_cast (show (n 1 - 1) + 1 = n 1 by omega)
        have h2' : (subWordCoordIndex 1 u₀ : ℝ) = (subWordCoordIndex 1 u₁ : ℝ) + 1 := by
          exact_mod_cast h2.symm
        push_cast; rw [h2']; congr 1; nlinarith [hsub]

/-- **Lemma 6.15 (`lem:H1surjSquare`, `L1966–2006`)**: suppose $d = 2$,
`#(I \ I^{(j)}) < min (n 0) (n 1)` for every stage `j`, and `SatisfiesNoCorner hn ω` holds. Then
$\phi_* : H_1(\mathcal{N}_{j, k+1}; G) \to H_1(\mathcal{N}_{j, k}; G)$ is surjective for every
$0 \le j \le k$ (in particular $0 \le j < k$) and every abelian group `G`. -/
theorem nerveProj_orientedHomology_one_surjective_of_noCorner {n : Fin 2 → ℕ}
    (hn : ∀ r, 2 ≤ n r) {ω : ℕ → NonemptySubsets (CubeIndex n)}
    (hcard : ∀ s : ℕ, ((Set.univ : Set (CubeIndex n)) \ (ω s).1).ncard < min (n 0) (n 1))
    (hnc : SatisfiesNoCorner hn ω) {j k : ℕ} (hjk : j ≤ k)
    [∀ s, DecidableEq ↥(ω s).1] (G : Type*) [AddCommGroup G] :
    Function.Surjective (orientedHomologyMap ((fractalCubeNIFS hn ω).nerveProj hjk) G 1) := by
  let Φ := fractalCubeNIFS hn ω
  have _ : ∀ s : ℕ, Nonempty ↥(ω s).1 := fun s ↦ (ω s).2.to_subtype
  obtain ⟨w₀, hex_good_lift⟩ := exists_good_lift_planar hn hcard hnc hjk
  -- Assemble the 1-cycle lift identically to Lemma 5.6:
  let _ : LinearOrder (StageWord (fun s ↦ ↥(ω s).1) j k) :=
    IsWellOrder.linearOrder WellOrderingRel
  let Ntop := (Φ.nerveComplex j (k + 1)).toPreAbstractSimplicialComplex
  let Nbot := (Φ.nerveComplex j k).toPreAbstractSimplicialComplex
  let vSec : Nbot.OrientedChain G 0 →ₗ[ℤ] Ntop.OrientedChain G 0 :=
    liftOrientedChain
      (fun s ↦ AddMonoidHom.mk'
        (fun g ↦ Ntop.orientedSimplexChain G
          (OrderedSimplex.ofVertex ⟨xiVertex hjk (Nat.le_succ k) (s 0) w₀,
            ((Φ.nerveComplex j (k + 1)).singleton_mem _)⟩) g)
        (Ntop.orientedSimplexChain_add G _))
      (fun s σ g ↦ by
        have hσ1 : σ = 1 := Equiv.ext fun i ↦ (Fin.eq_zero (σ i)).trans (Fin.eq_zero i).symm
        subst hσ1; simp)
  have hvSec_vertex : ∀ (u : StageWord (fun s ↦ ↥(ω s).1) j k) (g : G),
      vSec (Nbot.orientedTupleChain G ![u] g) =
        Ntop.orientedSimplexChain G
          (OrderedSimplex.ofVertex ⟨xiVertex hjk (Nat.le_succ k) u w₀,
            ((Φ.nerveComplex j (k + 1)).singleton_mem _)⟩) g := fun u g ↦ by
    let su : Nbot.OrderedSimplex 0 :=
      OrderedSimplex.ofVertex ⟨u, ((Φ.nerveComplex j k).singleton_mem u)⟩
    have hsu : (![u] : Fin 1 → _) = ⇑su := by ext i; rw [Fin.eq_zero i]; simp [su]
    rw [hsu, Nbot.orientedTupleChain_coe_orderedSimplex]
    dsimp only [vSec]; rw [liftOrientedChain_apply, AddMonoidHom.mk'_apply]; simp [su]
  have cell_lift : ∀ (c : Nbot.FaceCell 1) (g : G),
      ∃ y : Ntop.OrientedChain G 1,
        orientedChainMap (Φ.nerveProj hjk) G 1 y =
          (Nbot.orientedChainEquivFaceCell G 1).symm (Finsupp.single c g) ∧
        Ntop.orientedBoundary G 0 y =
          vSec (Nbot.orientedBoundary G 0
            ((Nbot.orientedChainEquivFaceCell G 1).symm (Finsupp.single c g))) := by
    intro c g
    let emb := c.1.1.orderEmbOfFin c.2
    let u₀ := emb 0; let u₁ := emb 1
    have hu_ne : u₀ ≠ u₁ := fun h ↦ Fin.zero_ne_one (emb.injective h)
    have hpair_eq : ({u₀, u₁} : Finset _) = c.1.1 := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [c.2, Finset.card_pair hu_ne])
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.orderEmbOfFin_mem c.1.1 c.2 0
      · rw [Finset.mem_singleton.mp hx1]; exact Finset.orderEmbOfFin_mem c.1.1 c.2 1
    have hpair_mem : ({u₀, u₁} : Finset _) ∈ Φ.nerveComplex j k := hpair_eq.symm ▸ c.1.2
    obtain ⟨w'₀, w'₁, hpair_top, hed₀, hed₁⟩ := hex_good_lift hu_ne hpair_mem
    let uLift₀ := xiVertex hjk (Nat.le_succ k) u₀ w'₀
    let uLift₁ := xiVertex hjk (Nat.le_succ k) u₁ w'₁
    have hpair_top' : ({uLift₀, uLift₁} : Finset _) ∈ Ntop :=
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr hpair_top
    have huLift₀_phi : Φ.nerveProj hjk uLift₀ = u₀ := by
      rw [Φ.nerveProj_apply]; dsimp only [uLift₀]
      conv_lhs =>
        rw [← (stageWordOneEquiv (fun s ↦ ↥(ω s).1) k).symm_apply_apply w'₀,
          stageWordOneEquiv_symm_apply (I := fun s ↦ ↥(ω s).1)]
      rw [← stageWordSnoc_def, phiVertex_stageWordSnoc]
    have huLift₁_phi : Φ.nerveProj hjk uLift₁ = u₁ := by
      rw [Φ.nerveProj_apply]; dsimp only [uLift₁]
      conv_lhs =>
        rw [← (stageWordOneEquiv (fun s ↦ ↥(ω s).1) k).symm_apply_apply w'₁,
          stageWordOneEquiv_symm_apply (I := fun s ↦ ↥(ω s).1)]
      rw [← stageWordSnoc_def, phiVertex_stageWordSnoc]
    have himg_top : Finset.univ.image ![uLift₀, uLift₁] ∈ Ntop := by
      have heq : Finset.univ.image ![uLift₀, uLift₁] = {uLift₀, uLift₁} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
      exact heq ▸ hpair_top'
    obtain ⟨τ₀, hτ₀_proj, hτ₀_bd⟩ :=
      exists_chain_connecting_edgePathRel_suffix Φ hjk G u₀ w₀ w'₀ hed₀ g
    obtain ⟨τ₁, hτ₁_proj, hτ₁_bd⟩ :=
      exists_chain_connecting_edgePathRel_suffix Φ hjk G u₁ w₀ w'₁ hed₁ g
    let e_chain := Ntop.orientedTupleChain G ![uLift₀, uLift₁] g
    refine ⟨e_chain - τ₁ + τ₀, ?_, ?_⟩
    · rw [map_add, map_sub, hτ₁_proj, hτ₀_proj, sub_zero, add_zero,
        Nbot.orientedChainEquivFaceCell_symm_single,
        orientedChainMap_orientedTupleChain_of_forall_mem (Φ.nerveProj hjk) G
          ⟨{uLift₀, uLift₁}, hpair_top', fun i ↦ by
            rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp⟩ g]
      have hcomp_emb : Φ.nerveProj hjk ∘ ![uLift₀, uLift₁] = ⇑emb := by
        ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
        · exact huLift₀_phi
        · exact huLift₁_phi
      rw [hcomp_emb]
    · rw [map_add, map_sub, hτ₁_bd, hτ₀_bd,
        Ntop.orientedBoundary_orientedTupleChain G himg_top, Fin.sum_univ_two,
        Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
      have hf0 : (![uLift₀, uLift₁] ∘ (0 : Fin 2).succAbove) = ![uLift₁] := by
        ext i; rw [Fin.eq_zero i]; rfl
      have hf1 : (![uLift₀, uLift₁] ∘ (1 : Fin 2).succAbove) = ![uLift₀] := by
        ext i; rw [Fin.eq_zero i]; rfl
      have ht₁ : Ntop.orientedTupleChain G ![uLift₁] g =
          Ntop.orientedSimplexChain G
            (OrderedSimplex.ofVertex ⟨uLift₁, (Φ.nerveComplex j (k + 1)).singleton_mem _⟩) g := by
        have hcoe : (![uLift₁] : Fin 1 → _) = ⇑(OrderedSimplex.ofVertex
            (⟨uLift₁, (Φ.nerveComplex j (k + 1)).singleton_mem _⟩ : Ntop.vertices)) := by
          ext i; rw [Fin.eq_zero i]; simp
        rw [hcoe, Ntop.orientedTupleChain_coe_orderedSimplex]
      have ht₀ : Ntop.orientedTupleChain G ![uLift₀] g =
          Ntop.orientedSimplexChain G
            (OrderedSimplex.ofVertex ⟨uLift₀, (Φ.nerveComplex j (k + 1)).singleton_mem _⟩) g := by
        have hcoe : (![uLift₀] : Fin 1 → _) = ⇑(OrderedSimplex.ofVertex
            (⟨uLift₀, (Φ.nerveComplex j (k + 1)).singleton_mem _⟩ : Ntop.vertices)) := by
          ext i; rw [Fin.eq_zero i]; simp
        rw [hcoe, Ntop.orientedTupleChain_coe_orderedSimplex]
      have himg_bot : Finset.univ.image ⇑emb ∈ Nbot := by
        have heq : Finset.univ.image ⇑emb = {u₀, u₁} := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, u₀, u₁]
          exact ⟨fun ⟨i, hi⟩ ↦ by rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [hi],
            fun h ↦ h.elim (fun hx ↦ ⟨0, hx.symm⟩) (fun hx ↦ ⟨1, hx.symm⟩)⟩
        exact heq ▸ (AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr hpair_mem)
      have hb0 : (⇑emb ∘ (0 : Fin 2).succAbove) = ![u₁] := by ext i; rw [Fin.eq_zero i]; rfl
      have hb1 : (⇑emb ∘ (1 : Fin 2).succAbove) = ![u₀] := by ext i; rw [Fin.eq_zero i]; rfl
      rw [hf0, hf1, ht₁, ht₀, Nbot.orientedChainEquivFaceCell_symm_single,
        Nbot.orientedBoundary_orientedTupleChain G himg_bot, Fin.sum_univ_two,
        Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
        hb0, hb1, map_add, map_neg, hvSec_vertex u₁ g, hvSec_vertex u₀ g]
      abel
  intro x
  rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨z, hz⟩, rfl⟩
  have hex_lift : ∀ f : Nbot.FaceCell 1 →₀ G,
      ∃ y : Ntop.OrientedChain G 1,
        orientedChainMap (Φ.nerveProj hjk) G 1 y =
          (Nbot.orientedChainEquivFaceCell G 1).symm f ∧
        Ntop.orientedBoundary G 0 y =
          vSec (Nbot.orientedBoundary G 0
            ((Nbot.orientedChainEquivFaceCell G 1).symm f)) := fun f ↦ by
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp, by simp⟩
    | add f₁ f₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨y₁, hy₁_p, hy₁_b⟩
      rcases ih₂ with ⟨y₂, hy₂_p, hy₂_b⟩
      exact ⟨y₁ + y₂, by rw [map_add, map_add, hy₁_p, hy₂_p],
        by rw [map_add, map_add, map_add, map_add, hy₁_b, hy₂_b]⟩
    | single c g => exact cell_lift c g
  obtain ⟨y, hy_proj, hy_bd⟩ := hex_lift (Nbot.orientedChainEquivFaceCell G 1 z)
  rw [LinearEquiv.symm_apply_apply] at hy_proj hy_bd
  have hz_bd : Nbot.orientedBoundary G 0 z = 0 := by
    rwa [LinearMap.mem_ker, Nbot.orientedOutBoundary_succ] at hz
  have hy_ker : y ∈ LinearMap.ker (Ntop.orientedOutBoundary G 1) := by
    rw [LinearMap.mem_ker, Ntop.orientedOutBoundary_succ, hy_bd, hz_bd, map_zero]
  refine ⟨Submodule.Quotient.mk ⟨y, hy_ker⟩, ?_⟩
  rw [orientedHomologyMap_mk]; congr 1; exact Subtype.ext hy_proj

end Papers.arxiv_2510_23255
