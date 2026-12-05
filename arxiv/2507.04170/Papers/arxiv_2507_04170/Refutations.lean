module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Akitaya, Matias Korman, Frederick
   Stock, "Input-Sensitive Reconfiguration of Sliding Cubes", arXiv:2507.04170,
   https://arxiv.org/abs/2507.04170. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04170.Defs
public import Papers.arxiv_2507_04170.Musketeers
public import Papers.arxiv_2507_04170.FixSoundness
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Concrete Counterexample Refutations for Sections 3–4

This module provides compiling, standard-Lean-axiom counterexamples refuting the literal claims
of **Lemma 3 (`lem:melt`, `main.tex:479-483`)**, **Lemma 4 (`lem:fix-connected`,
`main.tex:598-602`)** at Algorithm 2 lines 529, 532, and 534 (together with a parametric
height-`H` column obstruction family), and **Lemma 5 (`main.tex:633-635`) / Algorithm 1
(`Compactify`)** on a 14-module configuration carrying 6 verified peelable musketeers directly
above the extremal cluster.

## Main results

* `lem_melt_refuted`: refutes Lemma 3 (`lem:melt`) on a 6-module configuration (with or without
  arbitrary musketeers above the Steiner tree).
* `lem_fix_connected_refuted_line529`: refutes Lemma 4 at line 529 and `main.tex:604`.
* `lem_fix_connected_refuted_line532`: refutes Lemma 4 at line 532 and `main.tex:613`.
* `lem_fix_connected_refuted_line534`: refutes Lemma 4 at line 534 (`z_p = 0`).
* `fix_column_obstruction_family`: parametric height-`H` (`H ≥ 3`) obstruction family.
* `lem_compactify_refuted`: refutes Lemma 5 / Algorithm 1 (`Compactify`) with 6 peelable
  musketeers.
-/

public section

namespace Papers.arxiv_2507_04170

/-! ### Private Graph-Separation and Trace Helpers -/

private abbrev AdjIn (D : Config) (x y : Cell) : Prop :=
  x ∈ D ∧ y ∈ D ∧ Adjacent x y

private theorem adjIn_symm {D : Config} {a b : Cell}
    (h : Relation.ReflTransGen (AdjIn D) a b) : Relation.ReflTransGen (AdjIn D) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

private theorem adjIn_mono {D₁ D₂ : Config} (hsub : D₁ ⊆ D₂) {a b : Cell}
    (h : Relation.ReflTransGen (AdjIn D₁) a b) : Relation.ReflTransGen (AdjIn D₂) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ⟨hsub hstep.1, hsub hstep.2.1, hstep.2.2⟩

private theorem not_isConnected_of_cut {D : Config} (P : Cell → Prop) {v w : Cell}
    (hv : v ∈ D) (hw : w ∈ D) (hPv : P v) (hPw : ¬ P w)
    (hcut : ∀ a ∈ D, ∀ b ∈ D, Adjacent a b → P a → P b) : ¬ IsConnected D := by
  intro hconn
  have hreach := ((isConnected_iff D).mp hconn).2 v hv w hw
  have hpres : ∀ a b, Relation.ReflTransGen (AdjIn D) a b → P a → P b := by
    intro a b hab
    induction hab with
    | refl => exact id
    | tail _ hstep ih => exact fun hPa ↦ hcut _ hstep.1 _ hstep.2.1 hstep.2.2 (ih hPa)
  exact hPw (hpres v w hreach hPv)

private theorem adj_dx {x y z : ℤ} : Adjacent (x, y, z) (x + 1, y, z) := by
  simpa using adjacent_step .posX (x, y, z)

private theorem adj_dy {x y z : ℤ} : Adjacent (x, y, z) (x, y + 1, z) := by
  simpa using adjacent_step .posY (x, y, z)

private theorem adj_dz {x y z : ℤ} : Adjacent (x, y, z) (x, y, z + 1) := by
  simpa using adjacent_step .posZ (x, y, z)

private theorem adj_of_l1 {a b : Cell}
    (h : (a.1 - b.1).natAbs + (a.2.1 - b.2.1).natAbs + (a.2.2 - b.2.2).natAbs = 1) :
    Adjacent a b :=
  (adjacent_iff_l1Dist a b).mpr (by rw [l1Dist_eq_sum]; exact h)

private theorem adjacent_coord_cases {a b : Cell} (h : Adjacent a b) :
    (b = (a.1 + 1, a.2.1, a.2.2)) ∨ (b = (a.1 - 1, a.2.1, a.2.2)) ∨
    (b = (a.1, a.2.1 + 1, a.2.2)) ∨ (b = (a.1, a.2.1 - 1, a.2.2)) ∨
    (b = (a.1, a.2.1, a.2.2 + 1)) ∨ (b = (a.1, a.2.1, a.2.2 - 1)) := by
  obtain ⟨d, rfl⟩ := (adjacent_iff_exists_dir a b).mp h
  cases d <;> simp

private theorem not_isMovable_of_articulate {C : Config} {m : Cell}
    (h : IsArticulate C m) : ¬ IsMovable C m := by
  intro hm
  obtain ⟨b, hmv | hmv⟩ := (isMovable_iff C m).mp hm
  · exact ((isArticulate_iff C m).mp h).2 ((isSlide_iff_dir C m b).mp hmv).2.2.1
  · exact ((isArticulate_iff C m).mp h).2 ((isConvexTransition_iff_dir C m b).mp hmv).2.2.1

private theorem isQuasiCompactCell_zero_zero {C : Config} {z : ℤ}
    (hz : 0 ≤ z) (hmem : (0, 0, z) ∈ C) : IsQuasiCompactCell C (0, 0, z) := by
  rw [isQuasiCompactCell_iff]
  intro c hdom hnb
  rw [dominates_iff_of_nonneg le_rfl le_rfl hz] at hdom
  rw [isBelow_iff] at hnb
  dsimp only at hdom hnb
  have : c = (0, 0, z) := by ext <;> dsimp only <;> omega
  rwa [this]

private theorem isQuasiCompactCell_zero_one {C : Config} {z : ℤ}
    (hz : 0 ≤ z) (hcol : ∀ cz : ℤ, 0 ≤ cz → cz ≤ z → (0, 0, cz) ∈ C)
    (hself : (0, 1, z) ∈ C) : IsQuasiCompactCell C (0, 1, z) := by
  rw [isQuasiCompactCell_iff]
  intro c hdom hnb
  rw [dominates_iff_of_nonneg le_rfl zero_le_one hz] at hdom
  rw [isBelow_iff] at hnb
  rcases c with ⟨x, y, cz⟩
  dsimp only at hdom hnb
  have hx0 : x = 0 := by omega
  subst hx0
  have hy : y = 0 ∨ y = 1 := by omega
  rcases hy with rfl | rfl
  · exact hcol cz (by omega) (by omega)
  · have hcz : cz = z := by omega
    rwa [hcz]

private theorem isQuasiCompactCell_one_zero {C : Config} {z : ℤ}
    (hz : 0 ≤ z) (hcol : ∀ cz : ℤ, 0 ≤ cz → cz ≤ z → (0, 0, cz) ∈ C)
    (hself : (1, 0, z) ∈ C) : IsQuasiCompactCell C (1, 0, z) := by
  rw [isQuasiCompactCell_iff]
  intro c hdom hnb
  rw [dominates_iff_of_nonneg zero_le_one le_rfl hz] at hdom
  rw [isBelow_iff] at hnb
  rcases c with ⟨x, y, cz⟩
  dsimp only at hdom hnb
  have hy0 : y = 0 := by omega
  subst hy0
  have hx : x = 0 ∨ x = 1 := by omega
  rcases hx with rfl | rfl
  · exact hcol cz (by omega) (by omega)
  · have hcz : cz = z := by omega
    rwa [hcz]


/-! ### Section 3: Refutation of Lemma 3 (`lem:melt`, `main.tex:479-483`) -/

/-- Six-module connected configuration `C₅` in the nonnegative orthant with origin corner whose
top slice `z = 2` is an extremal cluster containing two non-quasi-compact modules
`T = {(0, 2, 2), (0, 3, 2)}` with no lower neighbors. -/
def configMeltC5 : Config :=
  {(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (0, 3, 2)}

/-- **Refutation of Lemma 3 (`lem:melt`, `main.tex:479-483`)**:
On `configMeltC5`, all standing and local hypotheses of Lemma 3 hold (`IsConnected`,
`HasOriginCorner`, extremal cluster `S = {(0, 0, 2), (0, 1, 2), (0, 2, 2), (0, 3, 2)}` at `z = 2`,
connected Steiner tree `T = {(0, 2, 2), (0, 3, 2)}` of all non-quasi-compact modules in `S`, where
every module in `T` has no lower neighbor). Yet moving every module in `T` with no lower neighbor
down by `(0, 0, -1)` produces a **disconnected** configuration—even if an arbitrary finite set `M`
of musketeer modules is attached at height `z ≥ 3`—so no valid trace of any length can reach it. -/
theorem lem_melt_refuted :
    let C := configMeltC5
    let S : Config := {(0, 0, 2), (0, 1, 2), (0, 2, 2), (0, 3, 2)}
    let T : Config := {(0, 2, 2), (0, 3, 2)}
    let T_lowered : Config := {(0, 2, 1), (0, 3, 1)}
    IsConnected C ∧ HasOriginCorner C ∧ IsExtremalCluster C 2 S ∧
    IsConnected T ∧
    (∀ m ∈ S, ¬ IsQuasiCompactCell C m ↔ m ∈ T) ∧
    (∀ m ∈ T, (m.1, m.2.1, m.2.2 - 1) ∉ C) ∧
    ∀ M : Config, (∀ c ∈ M, 3 ≤ c.2.2) →
      let C_after := (C \ T) ∪ T_lowered ∪ M
      ¬ IsConnected C_after ∧
      ∀ trace : List Config, IsValidTrace trace → trace.head? = some (C ∪ M) →
        trace.getLast? = some C_after → False := by
  intro C S T T_lowered
  have hC_conn : IsConnected C := by
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (0 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 0)) (b := (0, 0, 1)) (by simp) adj_dz
    have h2 := h1.insert_of_adj (a := (0, 0, 1)) (b := (0, 0, 2)) (by simp) adj_dz
    have h3 := h2.insert_of_adj (a := (0, 0, 2)) (b := (0, 1, 2)) (by simp) adj_dy
    have h4 := h3.insert_of_adj (a := (0, 1, 2)) (b := (0, 2, 2)) (by simp) adj_dy
    have h5 := h4.insert_of_adj (a := (0, 2, 2)) (b := (0, 3, 2)) (by simp) adj_dy
    have heq : C = {(0, 3, 2), (0, 2, 2), (0, 1, 2), (0, 0, 2), (0, 0, 1), (0, 0, 0)} := by decide
    exact heq ▸ h5
  have hC_orig : HasOriginCorner C := by
    rw [hasOriginCorner_iff, isPositiveOrthant_iff]
    refine ⟨?_, ⟨(0, 0, 0), by decide, rfl⟩, ⟨(0, 0, 0), by decide, rfl⟩,
      ⟨(0, 0, 0), by decide, rfl⟩⟩
    intro c hc
    simp only [C, configMeltC5, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  have hS_conn : IsConnected S := by
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (2 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 2)) (b := (0, 1, 2)) (by simp) adj_dy
    have h2 := h1.insert_of_adj (a := (0, 1, 2)) (b := (0, 2, 2)) (by simp) adj_dy
    have h3 := h2.insert_of_adj (a := (0, 2, 2)) (b := (0, 3, 2)) (by simp) adj_dy
    have heq : S = {(0, 3, 2), (0, 2, 2), (0, 1, 2), (0, 0, 2)} := by decide
    exact heq ▸ h3
  have hT_conn : IsConnected T := by
    have h0 := isConnected_singleton ((0 : ℤ), (2 : ℤ), (2 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 2, 2)) (b := (0, 3, 2)) (by simp) adj_dy
    have heq : T = {(0, 3, 2), (0, 2, 2)} := by decide
    exact heq ▸ h1
  have h002_qc : IsQuasiCompactCell C (0, 0, 2) :=
    isQuasiCompactCell_zero_zero (by decide) (by decide)
  have h012_qc : IsQuasiCompactCell C (0, 1, 2) :=
    isQuasiCompactCell_zero_one (by decide)
      (fun cz h1 h2 ↦ by
        have : cz = 0 ∨ cz = 1 ∨ cz = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide)
      (by decide)
  have h022_nqc : ¬ IsQuasiCompactCell C (0, 2, 2) := fun h ↦ by
    have hmem : (0, 1, 1) ∈ C := (isQuasiCompactCell_iff C _).mp h (0, 1, 1)
      (by rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)]; decide)
      (by rw [isBelow_iff]; decide)
    exact absurd hmem (by decide)
  have h032_nqc : ¬ IsQuasiCompactCell C (0, 3, 2) := fun h ↦ by
    have hmem : (0, 1, 1) ∈ C := (isQuasiCompactCell_iff C _).mp h (0, 1, 1)
      (by rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)]; decide)
      (by rw [isBelow_iff]; decide)
    exact absurd hmem (by decide)
  have hS_ext : IsExtremalCluster C 2 S := by
    rw [isExtremalCluster_iff, isCluster_iff]
    refine ⟨⟨?_, hS_conn, fun u _ v hv _ ↦ ?_⟩, ⟨(0, 2, 2), by decide, h022_nqc⟩, fun m hm hup ↦ ?_⟩
    · intro c hc
      rw [mem_slice_iff]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
    · obtain ⟨hvC, hvz⟩ := (mem_slice_iff C 2 v).mp hv
      simp only [C, configMeltC5, Finset.mem_insert, Finset.mem_singleton] at hvC
      rcases hvC with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (dsimp only at hvz; omega) | decide
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> exact absurd hup (by decide)
  have hS_nqc : ∀ m ∈ S, ¬ IsQuasiCompactCell C m ↔ m ∈ T := by
    intro m hm
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨fun h ↦ absurd h002_qc h, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd h012_qc h, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h022_nqc⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h032_nqc⟩
  have hT_nolow : ∀ m ∈ T, (m.1, m.2.1, m.2.2 - 1) ∉ C := by
    intro m hm
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> decide
  refine ⟨hC_conn, hC_orig, hS_ext, hT_conn, hS_nqc, hT_nolow, fun M hM ↦ ?_⟩
  intro C_after
  have hdisconn : ¬ IsConnected C_after := by
    refine not_isConnected_of_cut (fun c ↦ 2 ≤ c.2.1 ∧ c.2.2 = 1)
      (v := (0, 2, 1)) (w := (0, 0, 0))
      (Finset.mem_union_left _ (Finset.mem_union_right _ (by decide)))
      (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide)))
      ⟨le_rfl, rfl⟩ (by decide) ?_
    intro a ha b hb hadj ⟨hay, haz⟩
    have ha_cases : a = (0, 2, 1) ∨ a = (0, 3, 1) := by
      rcases Finset.mem_union.mp ha with ha1 | haM
      · rcases Finset.mem_union.mp ha1 with haCT | haTl
        · exfalso
          have haC : a ∈ C := (Finset.mem_sdiff.mp haCT).1
          simp only [C, configMeltC5, Finset.mem_insert, Finset.mem_singleton] at haC
          rcases haC with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at hay haz; omega)
        · simp only [T_lowered, Finset.mem_insert, Finset.mem_singleton] at haTl
          exact haTl
      · have := hM a haM; omega
    rcases Finset.mem_union.mp hb with hb1 | hbM
    · rcases Finset.mem_union.mp hb1 with hbCT | hbTl
      · exfalso
        have hbC : b ∈ C := (Finset.mem_sdiff.mp hbCT).1
        have hbT : b ∉ T := (Finset.mem_sdiff.mp hbCT).2
        rw [adjacent_iff_l1Dist, l1Dist_eq_sum] at hadj
        simp only [C, configMeltC5, Finset.mem_insert, Finset.mem_singleton] at hbC
        rcases ha_cases with rfl | rfl <;>
          rcases hbC with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact hbT (by decide) | (dsimp only at hadj; omega)
      · simp only [T_lowered, Finset.mem_insert, Finset.mem_singleton] at hbTl
        rcases hbTl with rfl | rfl <;> exact ⟨by decide, rfl⟩
    · exfalso
      have hbz : 3 ≤ b.2.2 := hM b hbM
      rw [adjacent_iff_l1Dist, l1Dist_eq_sum] at hadj
      omega
  refine ⟨hdisconn, fun trace hval hhead hlast ↦ ?_⟩
  cases htr : trace with
  | nil => exact absurd htr hval.nonempty
  | cons a rest =>
    cases rest with
    | nil =>
      rw [htr, List.head?_singleton, Option.some.injEq] at hhead
      rw [htr, List.getLast?_singleton, Option.some.injEq] at hlast
      have heq : C ∪ M = C_after := hhead.symm.trans hlast
      have hmem : (0, 2, 1) ∈ C ∪ M :=
        heq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (by decide))
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact absurd h1 (by decide)
      · have := hM _ h2; dsimp only at this; omega
    | cons b bs =>
      have hlast_conn : ∀ (x y : Config) (zs : List Config),
          IsValidTrace (x :: y :: zs) → ∀ Z, (x :: y :: zs).getLast? = some Z → IsConnected Z := by
        intro x y zs
        induction zs generalizing x y with
        | nil =>
          intro hv Z hl
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
          exact hl ▸ (isValidTrace_cons_cons.mp hv).1.isConnected_target
        | cons z zs' ihz =>
          intro hv Z hl
          exact ihz y z (isValidTrace_cons_cons.mp hv).2 Z (by simpa using hl)
      exact hdisconn (hlast_conn a b bs (htr ▸ hval) C_after (htr ▸ hlast))

/-! ### Section 4: Refutations of Lemma 4 (`lem:fix-connected`, `main.tex:598-602`) -/

/-- Post-`Lower` configuration obtained from `configMeltC5` by moving leaf `(0, 3, 2)` below its
parent `(0, 2, 2)` to `(0, 2, 1)` (`main.tex:459`) while leaving root `(0, 2, 2)` as a straggler
(`main.tex:473`). -/
def configFixLine529 : Config :=
  {(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (0, 2, 1)}

/-- **Refutation of Lemma 4 (`lem:fix-connected`, `main.tex:598-602`) at Algorithm 2 line 529 and
`main.tex:604`**:
On `configFixLine529`, the root straggler `m = (0, 2, 2)` satisfies all standing and local
hypotheses (`IsConnected`, `HasOriginCorner`, extremal cluster `S = {(0,0,2), (0,1,2), (0,2,2)}`,
`IsFixable`, `¬ IsQuasiCompactCell`, lower neighbor `(0, 2, 1) ∈ C`, `m.1 = 0`, and all monotonic
`-m` neighbors occupied). Yet `m` is **articulate** (`¬ IsMovable`), refuting `main.tex:604` and
making Algorithm 2 line 529 disconnect `(0, 2, 1)`. -/
theorem lem_fix_connected_refuted_line529 :
    let C := configFixLine529
    let S : Config := {(0, 0, 2), (0, 1, 2), (0, 2, 2)}
    let m : Cell := (0, 2, 2)
    IsConnected C ∧ HasOriginCorner C ∧ IsExtremalCluster C 2 S ∧
    IsFixable C 2 S m ∧ ¬ IsQuasiCompactCell C m ∧
    (m.1, m.2.1, m.2.2 - 1) ∈ C ∧ m.1 = 0 ∧
    (m.1, m.2.1 - 1, m.2.2) ∈ C ∧
    IsArticulate C m ∧ ¬ IsMovable C m := by
  intro C S m
  have hC_conn : IsConnected C := by
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (0 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 0)) (b := (0, 0, 1)) (by simp) adj_dz
    have h2 := h1.insert_of_adj (a := (0, 0, 1)) (b := (0, 0, 2)) (by simp) adj_dz
    have h3 := h2.insert_of_adj (a := (0, 0, 2)) (b := (0, 1, 2)) (by simp) adj_dy
    have h4 := h3.insert_of_adj (a := (0, 1, 2)) (b := (0, 2, 2)) (by simp) adj_dy
    have h5 := h4.insert_of_adj (a := (0, 2, 2)) (b := (0, 2, 1)) (by simp) (adj_of_l1 (by decide))
    have heq : C = {(0, 2, 1), (0, 2, 2), (0, 1, 2), (0, 0, 2), (0, 0, 1), (0, 0, 0)} := by decide
    exact heq ▸ h5
  have hC_orig : HasOriginCorner C := by
    rw [hasOriginCorner_iff, isPositiveOrthant_iff]
    refine ⟨?_, ⟨(0, 0, 0), by decide, rfl⟩, ⟨(0, 0, 0), by decide, rfl⟩,
      ⟨(0, 0, 0), by decide, rfl⟩⟩
    intro c hc
    simp only [C, configFixLine529, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩
  have hS_conn : IsConnected S := by
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (2 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 2)) (b := (0, 1, 2)) (by simp) adj_dy
    have h2 := h1.insert_of_adj (a := (0, 1, 2)) (b := (0, 2, 2)) (by simp) adj_dy
    have heq : S = {(0, 2, 2), (0, 1, 2), (0, 0, 2)} := by decide
    exact heq ▸ h2
  have h002_qc : IsQuasiCompactCell C (0, 0, 2) :=
    isQuasiCompactCell_zero_zero (by decide) (by decide)
  have h012_qc : IsQuasiCompactCell C (0, 1, 2) :=
    isQuasiCompactCell_zero_one (by decide)
      (fun cz h1 h2 ↦ by
        have : cz = 0 ∨ cz = 1 ∨ cz = 2 := by omega
        rcases this with rfl | rfl | rfl <;> decide)
      (by decide)
  have hm_nqc : ¬ IsQuasiCompactCell C m := fun h ↦ by
    have hmem : (0, 1, 1) ∈ C := (isQuasiCompactCell_iff C m).mp h (0, 1, 1)
      (by rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)]; decide)
      (by rw [isBelow_iff]; decide)
    exact absurd hmem (by decide)
  have hS_clus : IsCluster C 2 S := by
    rw [isCluster_iff]
    refine ⟨fun c hc ↦ ?_, hS_conn, fun _ _ v hv _ ↦ ?_⟩
    · rw [mem_slice_iff]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
    · obtain ⟨hvC, hvz⟩ := (mem_slice_iff C 2 v).mp hv
      simp only [C, configFixLine529, Finset.mem_insert, Finset.mem_singleton] at hvC
      rcases hvC with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (dsimp only at hvz; omega) | decide
  have hS_ext : IsExtremalCluster C 2 S := by
    rw [isExtremalCluster_iff]
    refine ⟨hS_clus, ⟨m, by decide, hm_nqc⟩, fun w hw hup ↦ ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> exact absurd hup (by decide)
  have hS_fix : IsFixable C 2 S m := by
    rw [isFixable_iff]
    refine ⟨hS_clus, by decide, fun w hw _ hne ↦ ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact h002_qc
    · exact h012_qc
    · exact absurd rfl hne
  have hm_art : IsArticulate C m := by
    rw [isArticulate_iff]
    refine ⟨by decide, not_isConnected_of_cut (fun c ↦ c = (0, 2, 1))
      (v := (0, 2, 1)) (w := (0, 0, 0)) (by decide) (by decide) rfl (by decide) ?_⟩
    intro a _ b hb hadj ha
    subst ha
    have hbC : b ∈ C := Finset.mem_of_mem_erase hb
    have hbm : b ≠ m := (Finset.mem_erase.mp hb).1
    rw [adjacent_iff_l1Dist, l1Dist_eq_sum] at hadj
    simp only [C, configFixLine529, Finset.mem_insert, Finset.mem_singleton] at hbC
    rcases hbC with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hbm | rfl | (dsimp only at hadj; omega)
  exact ⟨hC_conn, hC_orig, hS_ext, hS_fix, hm_nqc, by decide, rfl, by decide,
    hm_art, not_isMovable_of_articulate hm_art⟩

/-- Base 8-module configuration `C₈` (`towerConfig 2`) together with a vertical compact tower of
height `H` along `(0, 0, 3..H)` (`towerConfig 8` carries 6 peelable musketeers directly on the
extremal cluster `z = 2`). -/
def towerConfig (H : ℕ) : Config :=
  {(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1), (0, 0, 2), (1, 0, 2), (0, 1, 2), (1, 1, 2)} ∪
  (Finset.Icc 3 H).image (fun z : ℕ ↦ ((0 : ℤ), (0 : ℤ), (z : ℤ)))

/-- Base 2×2 extremal cluster `S₈ = {(0,0,2), (1,0,2), (0,1,2), (1,1,2)}` at slice `z = 2`. -/
def extremalClusterS8 : Config :=
  {(0, 0, 2), (1, 0, 2), (0, 1, 2), (1, 1, 2)}

private theorem mem_towerConfig_iff (H : ℕ) (c : Cell) :
    c ∈ towerConfig H ↔
      c ∈ ({(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1),
            (0, 0, 2), (1, 0, 2), (0, 1, 2), (1, 1, 2)} : Config) ∨
      ∃ z : ℕ, 3 ≤ z ∧ z ≤ H ∧ c = (0, 0, (z : ℤ)) := by
  simp only [towerConfig, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (h | ⟨z, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨z, h1, h2, rfl⟩
  · rintro (h | ⟨z, h1, h2, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨z, ⟨h1, h2⟩, rfl⟩

private theorem towerConfig_card (H : ℕ) (hH : 2 ≤ H) : (towerConfig H).card = H + 6 := by
  induction H, hH using Nat.le_induction with
  | base =>
    have heq : towerConfig 2 = {(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1),
        (0, 0, 2), (1, 0, 2), (0, 1, 2), (1, 1, 2)} := by
      ext c; simp only [mem_towerConfig_iff]
      exact ⟨fun h ↦ h.elim id (fun ⟨_, h1, h2, _⟩ ↦ by omega), Or.inl⟩
    rw [heq]; decide
  | succ k hk ih =>
    have heq : towerConfig (k + 1) = insert (0, 0, ((k + 1 : ℕ) : ℤ)) (towerConfig k) := by
      ext c; simp only [mem_towerConfig_iff, Finset.mem_insert]
      constructor
      · rintro (h | ⟨z, h1, h2, rfl⟩)
        · exact Or.inr (Or.inl h)
        · by_cases hz : z = k + 1
          · exact Or.inl (by rw [hz])
          · exact Or.inr (Or.inr ⟨z, h1, by omega, rfl⟩)
      · rintro (rfl | h | ⟨z, h1, h2, rfl⟩)
        · exact Or.inr ⟨k + 1, by omega, le_rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨z, h1, by omega, rfl⟩
    have hnot : ((0 : ℤ), (0 : ℤ), ((k + 1 : ℕ) : ℤ)) ∉ towerConfig k := by
      intro h
      rcases (mem_towerConfig_iff k _).mp h with h1 | ⟨z, _, hz2, h2⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
          have := congrArg (fun c : Cell ↦ c.2.2) h2 <;> dsimp only at this <;> omega
      · have := congrArg (fun c : Cell ↦ c.2.2) h2; dsimp only at this; omega
    rw [heq, Finset.card_insert_of_notMem hnot, ih]

/-- Shared structural verification for `towerConfig H` (`H ≥ 2`): `HasOriginCorner`,
`FixCaseIiiSpec`, compact column `(0, 0, z)` (`0 ≤ z ≤ H`), compact yet articulate `q = (0, 0, 1)`,
and disconnected post-line-532 configuration. -/
private theorem towerConfig_core (H : ℕ) :
    let C := towerConfig H
    let S := extremalClusterS8
    let m : Cell := (1, 1, 2)
    let p : Cell := (0, 1, 1)
    let q : Cell := (0, 0, 1)
    HasOriginCorner C ∧ FixCaseIiiSpec C 2 S m p q ∧
    (∀ z : ℕ, z ≤ H → IsCompactCell C (0, 0, (z : ℤ))) ∧
    IsCompactCell C q ∧ IsArticulate C q ∧ ¬ IsMovable C q ∧
    ¬ IsConnected (insert p (C.erase q)) := by
  intro C S m p q
  have hbase_conn : IsConnected
      ({(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1),
        (0, 0, 2), (1, 0, 2), (0, 1, 2), (1, 1, 2)} : Config) := by
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (0 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 0)) (b := (0, 0, 1)) (by simp) (adj_of_l1 (by decide))
    have h2 := h1.insert_of_adj (a := (0, 0, 1)) (b := (1, 0, 1)) (by simp) (adj_of_l1 (by decide))
    have h3 := h2.insert_of_adj (a := (1, 0, 1)) (b := (1, 1, 1)) (by simp) (adj_of_l1 (by decide))
    have h4 := h3.insert_of_adj (a := (1, 1, 1)) (b := (1, 1, 2)) (by simp) (adj_of_l1 (by decide))
    have h5 := h4.insert_of_adj (a := (1, 1, 2)) (b := (1, 0, 2)) (by simp) (adj_of_l1 (by decide))
    have h6 := h5.insert_of_adj (a := (1, 0, 2)) (b := (0, 0, 2)) (by simp) (adj_of_l1 (by decide))
    have h7 := h6.insert_of_adj (a := (0, 0, 2)) (b := (0, 1, 2)) (by simp) (adj_of_l1 (by decide))
    have heq : ({(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1),
        (0, 0, 2), (1, 0, 2), (0, 1, 2), (1, 1, 2)} : Config) =
        {(0, 1, 2), (0, 0, 2), (1, 0, 2), (1, 1, 2),
         (1, 1, 1), (1, 0, 1), (0, 0, 1), (0, 0, 0)} := by decide
    exact heq ▸ h7
  have hC_conn : IsConnected C := by
    have hstep : ∀ k : ℕ, IsConnected (towerConfig k) := by
      intro k
      induction k with
      | zero =>
        have heq : towerConfig 0 = {(0, 0, 0), (0, 0, 1), (1, 0, 1), (1, 1, 1),
            (0, 0, 2), (1, 0, 2), (0, 1, 2), (1, 1, 2)} := by
          ext c; simp only [mem_towerConfig_iff]
          exact ⟨fun h ↦ h.elim id (fun ⟨_, h1, h2, _⟩ ↦ by omega), Or.inl⟩
        rw [heq]; exact hbase_conn
      | succ k ihk =>
        by_cases hk : k + 1 < 3
        · have heq : towerConfig (k + 1) = towerConfig k := by
            ext c; simp only [mem_towerConfig_iff]
            exact ⟨fun h ↦ h.elim Or.inl (fun ⟨_, h1, h2, _⟩ ↦ by omega),
              fun h ↦ h.elim Or.inl (fun ⟨_, h1, h2, _⟩ ↦ by omega)⟩
          rw [heq]; exact ihk
        · have heq : towerConfig (k + 1) = insert (0, 0, ((k + 1 : ℕ) : ℤ)) (towerConfig k) := by
            ext c; simp only [mem_towerConfig_iff, Finset.mem_insert]
            constructor
            · rintro (h | ⟨z, h1, h2, rfl⟩)
              · exact Or.inr (Or.inl h)
              · by_cases hz : z = k + 1
                · exact Or.inl (by rw [hz])
                · exact Or.inr (Or.inr ⟨z, h1, by omega, rfl⟩)
            · rintro (rfl | h | ⟨z, h1, h2, rfl⟩)
              · exact Or.inr ⟨k + 1, by omega, le_rfl, rfl⟩
              · exact Or.inl h
              · exact Or.inr ⟨z, h1, by omega, rfl⟩
          rw [heq]
          have hprev : (0, 0, (k : ℤ)) ∈ towerConfig k := by
            rw [mem_towerConfig_iff]
            by_cases hk2 : k = 2
            · subst hk2; exact Or.inl (by decide)
            · exact Or.inr ⟨k, by omega, le_rfl, rfl⟩
          exact ihk.insert_of_adj hprev
            (by simpa [Int.natCast_succ] using adj_dz (x := 0) (y := 0) (z := (k : ℤ)))
    exact hstep H
  have hpos : IsPositiveOrthant C := by
    rw [isPositiveOrthant_iff]; intro c hc
    rcases (mem_towerConfig_iff H c).mp hc with h | ⟨z, _, _, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, by decide⟩
    · dsimp only; omega
  have horig : HasOriginCorner C := by
    rw [hasOriginCorner_iff]
    have h0 : (0, 0, 0) ∈ C := (mem_towerConfig_iff H _).mpr (Or.inl (by decide))
    exact ⟨hpos, ⟨(0, 0, 0), h0, rfl⟩, ⟨(0, 0, 0), h0, rfl⟩, ⟨(0, 0, 0), h0, rfl⟩⟩
  have hcol_comp : ∀ z : ℕ, z ≤ H → IsCompactCell C (0, 0, (z : ℤ)) := by
    intro z hz
    rw [isCompactCell_iff]; intro c hdom
    rw [dominates_iff_of_nonneg (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega)] at hdom
    rcases c with ⟨x, y, cz⟩; dsimp only at hdom
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0; subst hy0
    rw [mem_towerConfig_iff]
    by_cases hcz : cz ≤ 2
    · left
      have : cz = 0 ∨ cz = 1 ∨ cz = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · exact Or.inr ⟨cz.toNat, by omega, by omega, by ext <;> dsimp only; omega⟩
  have hq_comp : IsCompactCell C q := by
    rw [isCompactCell_iff]; intro c hdom
    rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)] at hdom
    rcases c with ⟨x, y, cz⟩; dsimp only [q] at hdom
    have : (x, y, cz) = (0, 0, 0) ∨ (x, y, cz) = (0, 0, 1) := by
      have : x = 0 ∧ y = 0 ∧ (cz = 0 ∨ cz = 1) := by omega
      rcases this with ⟨rfl, rfl, rfl | rfl⟩ <;> simp
    rcases this with heq | heq <;>
      (rw [heq]; exact (mem_towerConfig_iff H _).mpr (Or.inl (by decide)))
  have hS_conn : IsConnected S := by
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (2 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 2)) (b := (1, 0, 2)) (by simp) (adj_of_l1 (by decide))
    have h2 := h1.insert_of_adj (a := (0, 0, 2)) (b := (0, 1, 2)) (by simp) (adj_of_l1 (by decide))
    have h3 := h2.insert_of_adj (a := (1, 0, 2)) (b := (1, 1, 2)) (by simp) (adj_of_l1 (by decide))
    have heq : S = {(1, 1, 2), (0, 1, 2), (1, 0, 2), (0, 0, 2)} := by decide
    exact heq ▸ h3
  have hS_clus : IsCluster C 2 S := by
    rw [isCluster_iff]
    refine ⟨fun c hc ↦ ?_, hS_conn, fun _ _ v hv _ ↦ ?_⟩
    · rw [mem_slice_iff]
      simp only [S, extremalClusterS8, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        exact ⟨(mem_towerConfig_iff H _).mpr (Or.inl (by decide)), rfl⟩
    · obtain ⟨hvC, hvz⟩ := (mem_slice_iff C 2 v).mp hv
      rcases (mem_towerConfig_iff H v).mp hvC with h | ⟨z, hz1, _, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | (dsimp only at hvz; omega) | decide
      · dsimp only at hvz; omega
  have h002_qc : IsQuasiCompactCell C (0, 0, 2) :=
    isQuasiCompactCell_zero_zero (by decide) ((mem_towerConfig_iff H _).mpr (Or.inl (by decide)))
  have hcol2 : ∀ cz : ℤ, 0 ≤ cz → cz ≤ 2 → (0, 0, cz) ∈ C := fun cz h1 h2 ↦ by
    have : cz = 0 ∨ cz = 1 ∨ cz = 2 := by omega
    rcases this with rfl | rfl | rfl <;> exact (mem_towerConfig_iff H _).mpr (Or.inl (by decide))
  have h102_qc : IsQuasiCompactCell C (1, 0, 2) :=
    isQuasiCompactCell_one_zero (by decide) hcol2
      ((mem_towerConfig_iff H _).mpr (Or.inl (by decide)))
  have h012_qc : IsQuasiCompactCell C (0, 1, 2) :=
    isQuasiCompactCell_zero_one (by decide) hcol2
      ((mem_towerConfig_iff H _).mpr (Or.inl (by decide)))
  have hp_not : p ∉ C := by
    intro h
    rcases (mem_towerConfig_iff H p).mp h with h1 | ⟨z, hz1, _, h2⟩
    · exact absurd h1 (by decide)
    · have := congrArg (fun c : Cell ↦ c.2.2) h2; dsimp only [p] at this; omega
  have hm_nqc : ¬ IsQuasiCompactCell C m := fun h ↦ hp_not <|
    (isQuasiCompactCell_iff C m).mp h p
      (by rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)]; decide)
      (by rw [isBelow_iff]; decide)
  have hS_ext : IsExtremalCluster C 2 S := by
    rw [isExtremalCluster_iff]
    refine ⟨hS_clus, ⟨m, by decide, hm_nqc⟩, fun w hw hup ↦ ?_⟩
    simp only [S, extremalClusterS8, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rcases (mem_towerConfig_iff H _).mp hup with h1 | ⟨z, hz1, hz2, h2⟩
      · exact absurd h1 (by decide)
      · have hz3 : z = 3 := by
          have := congrArg (fun c : Cell ↦ c.2.2) h2; dsimp only at this; omega
        exact (hcol_comp 3 (hz3 ▸ hz2)).isQuasiCompactCell
    · rcases (mem_towerConfig_iff H _).mp hup with h1 | ⟨_, _, _, h2⟩
      · exact absurd h1 (by decide)
      · have := congrArg Prod.fst h2; dsimp only at this; omega
    · rcases (mem_towerConfig_iff H _).mp hup with h1 | ⟨_, _, _, h2⟩
      · exact absurd h1 (by decide)
      · have := congrArg (fun c : Cell ↦ c.2.1) h2; dsimp only at this; omega
    · rcases (mem_towerConfig_iff H _).mp hup with h1 | ⟨_, _, _, h2⟩
      · exact absurd h1 (by decide)
      · have := congrArg Prod.fst h2; dsimp only at this; omega
  have hS_fix : IsFixable C 2 S m := by
    rw [isFixable_iff]
    refine ⟨hS_clus, by decide, fun w hw _ hne ↦ ?_⟩
    simp only [S, extremalClusterS8, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h002_qc
    · exact h102_qc
    · exact h012_qc
    · exact absurd rfl hne
  -- `m = (1, 1, 2)` is nonarticulate in `C`: its 3 neighbors `(1,0,2), (0,1,2), (1,1,1)` all
  -- connect to `(0,0,2)` inside `C.erase m`.
  have hm_na : IsNonarticulate C m := by
    rw [isNonarticulate_iff]
    refine ⟨(mem_towerConfig_iff H _).mpr (Or.inl (by decide)),
      hC_conn.erase_of_neighbors_connected ⟨(0, 0, 2), Finset.mem_erase.mpr
        ⟨by decide, (mem_towerConfig_iff H _).mpr (Or.inl (by decide))⟩⟩ ?_⟩
    have h002 : (0, 0, 2) ∈ C.erase m :=
      Finset.mem_erase.mpr ⟨by decide, (mem_towerConfig_iff H _).mpr (Or.inl (by decide))⟩
    have h001 : (0, 0, 1) ∈ C.erase m :=
      Finset.mem_erase.mpr ⟨by decide, (mem_towerConfig_iff H _).mpr (Or.inl (by decide))⟩
    have h101 : (1, 0, 1) ∈ C.erase m :=
      Finset.mem_erase.mpr ⟨by decide, (mem_towerConfig_iff H _).mpr (Or.inl (by decide))⟩
    have to_002 : ∀ u ∈ C.erase m, Adjacent m u →
        Relation.ReflTransGen (AdjIn (C.erase m)) u (0, 0, 2) := by
      intro u hu hadj
      have huC : u ∈ C := Finset.mem_of_mem_erase hu
      rcases (mem_towerConfig_iff H u).mp huC with h1 | ⟨z, hz1, _, rfl⟩
      · rw [adjacent_iff_l1Dist, l1Dist_eq_sum] at hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only [m] at hadj; omega
        · dsimp only [m] at hadj; omega
        · dsimp only [m] at hadj; omega
        · -- `(1, 1, 1) → (1, 0, 1) → (0, 0, 1) → (0, 0, 2)`
          exact ((Relation.ReflTransGen.single ⟨hu, h101, adj_of_l1 (by decide)⟩).tail
            ⟨h101, h001, adj_of_l1 (by decide)⟩).tail ⟨h001, h002, adj_of_l1 (by decide)⟩
        · dsimp only [m] at hadj; omega
        · exact Relation.ReflTransGen.single ⟨hu, h002, adj_of_l1 (by decide)⟩
        · exact Relation.ReflTransGen.single ⟨hu, h002, adj_of_l1 (by decide)⟩
        · dsimp only [m] at hadj; omega
      · rw [adjacent_iff_l1Dist, l1Dist_eq_sum] at hadj; dsimp only [m] at hadj; omega
    exact fun u hu v hv hmu hmv ↦ (to_002 u hu hmu).trans (adjIn_symm (to_002 v hv hmv))
  have hspec : FixCaseIiiSpec C 2 S m p q := by
    rw [fixCaseIiiSpec_iff]
    refine ⟨hC_conn, hpos, hS_ext, hS_fix, hm_nqc, hm_na, fun w hw hnq ↦ ?_,
      by decide, by decide,
      (mem_towerConfig_iff H _).mpr (Or.inl (by decide)),
      (mem_towerConfig_iff H _).mpr (Or.inl (by decide)),
      fun _ ↦ (mem_towerConfig_iff H _).mpr (Or.inl (by decide)),
      Or.inl ⟨rfl, rfl⟩, by decide, by decide, hp_not, fun z hz1 hz2 ↦ ?_, rfl⟩
    · simp only [S, extremalClusterS8, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd h002_qc hnq
      · exact absurd h102_qc hnq
      · exact absurd h012_qc hnq
      · exact (mem_towerConfig_iff H _).mpr (Or.inl (by decide))
    · dsimp only [p] at hz1
      have hz2' : z = 2 := by omega
      subst hz2'
      exact ⟨(mem_towerConfig_iff H _).mpr (Or.inl (by decide)),
        (mem_towerConfig_iff H _).mpr (Or.inl (by decide))⟩
  -- Both `C.erase q` and `insert p (C.erase q)` isolate `(0, 0, 0)`.
  have hcut_000 : ∀ D : Config, (D = C.erase q ∨ D = insert p (C.erase q)) → ¬ IsConnected D := by
    intro D hD
    have h0_in : (0, 0, 0) ∈ D := by
      rcases hD with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨by decide, (mem_towerConfig_iff H _).mpr (Or.inl (by decide))⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨by decide, (mem_towerConfig_iff H _).mpr (Or.inl (by decide))⟩)
    have hm_in : m ∈ D := by
      rcases hD with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨by decide, (mem_towerConfig_iff H _).mpr (Or.inl (by decide))⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨by decide, (mem_towerConfig_iff H _).mpr (Or.inl (by decide))⟩)
    refine not_isConnected_of_cut (fun c ↦ c = (0, 0, 0)) h0_in hm_in rfl (by decide) ?_
    intro a _ b hb hadj ha
    subst ha
    rw [adjacent_iff_l1Dist, l1Dist_eq_sum] at hadj
    have hb_cases : b = p ∨ (b ≠ q ∧ b ∈ C) := by
      rcases hD with rfl | rfl
      · exact Or.inr (Finset.mem_erase.mp hb)
      · rcases Finset.mem_insert.mp hb with rfl | her
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_erase.mp her)
    rcases hb_cases with rfl | ⟨hbq, hbC⟩
    · dsimp only [p] at hadj; omega
    · rcases (mem_towerConfig_iff H b).mp hbC with h1 | ⟨z, hz1, _, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact absurd rfl hbq | rfl | (dsimp only at hadj; omega)
      · dsimp only at hadj; omega
  have hq_art : IsArticulate C q :=
    (isArticulate_iff C q).mpr ⟨(mem_towerConfig_iff H _).mpr (Or.inl (by decide)),
      hcut_000 (C.erase q) (Or.inl rfl)⟩
  exact ⟨horig, hspec, hcol_comp, hq_comp, hq_art, not_isMovable_of_articulate hq_art,
    hcut_000 (insert p (C.erase q)) (Or.inr rfl)⟩

/-- **Refutation of Lemma 4 (`lem:fix-connected`, `main.tex:598-602`), `main.tex:613`, and
Algorithm 2 line 532**:
On the 8-module configuration `C₈ = towerConfig 2` with `m = (1, 1, 2)`, `p = (0, 1, 1)`, and
`q = (0, 0, 1)`, all standing and local hypotheses of Lemma 4 hold (`HasOriginCorner`,
`FixCaseIiiSpec`, `m` nonarticulate and fixable, `p` unique closest dominated empty cell, and `q`
compact). Yet `q` is **articulate** (directly refuting `main.tex:613`), `¬ IsMovable C₈ q`, and
line 532 (`q → p`) disconnects `(0, 0, 0)`. -/
theorem lem_fix_connected_refuted_line532 :
    let C := towerConfig 2
    let S := extremalClusterS8
    let m : Cell := (1, 1, 2)
    let p : Cell := (0, 1, 1)
    let q : Cell := (0, 0, 1)
    C.card = 8 ∧ HasOriginCorner C ∧ FixCaseIiiSpec C 2 S m p q ∧
    IsCompactCell C q ∧ IsArticulate C q ∧ ¬ IsMovable C q ∧
    ¬ IsConnected (insert p (C.erase q)) := by
  obtain ⟨horig, hspec, _, hq_comp, hq_art, hq_nmv, hdisc⟩ := towerConfig_core 2
  exact ⟨towerConfig_card 2 le_rfl, horig, hspec, hq_comp, hq_art, hq_nmv, hdisc⟩

/-- Eight-module configuration `C₈''` where `m = (1, 1, 1)`, `p = (0, 1, 0)` (`z_p = 0`), and
`q = (0, 0, 0)` is compact and nonarticulate so line 532 succeeds, yet line 534 (`i = 1`, sliding
`(0, 0, 1) → (0, 0, 0)`) isolates `(0, 0, 2)` and disconnects the configuration. -/
def configFixLine534 : Config :=
  {(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1), (0, 0, 2)}

/-- **Refutation of Lemma 4 (`lem:fix-connected`, `main.tex:598-602`) at Algorithm 2 line 534**:
Even when `z_p = 0` and `q = (0, 0, 0)` IS nonarticulate so line 532 (`q → p`) executes as a valid
slide producing a connected configuration `C₁`, line 534 (`i = 1`, sliding `(0, 0, 1) → (0, 0, 0)`)
attempts to move an articulate module and disconnects `(0, 0, 2)`. -/
theorem lem_fix_connected_refuted_line534 :
    let C := configFixLine534
    let S : Config := {(0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1)}
    let m : Cell := (1, 1, 1)
    let p : Cell := (0, 1, 0)
    let q : Cell := (0, 0, 0)
    let C₁ : Config := insert p (C.erase q)
    C.card = 8 ∧ HasOriginCorner C ∧ FixCaseIiiSpec C 1 S m p q ∧
    IsCompactCell C q ∧ IsNonarticulate C q ∧ IsSlide C q p ∧ IsConnected C₁ ∧
    IsArticulate C₁ (0, 0, 1) ∧ ¬ IsSlide C₁ (0, 0, 1) (0, 0, 0) ∧
    ¬ IsConnected (insert (0, 0, 0) (C₁.erase (0, 0, 1))) := by
  intro C S m p q C₁
  have hC_conn : IsConnected C := by
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (2 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 2)) (b := (0, 0, 1)) (by simp) (adj_of_l1 (by decide))
    have h2 := h1.insert_of_adj (a := (0, 0, 1)) (b := (0, 1, 1)) (by simp) (adj_of_l1 (by decide))
    have h3 := h2.insert_of_adj (a := (0, 1, 1)) (b := (1, 1, 1)) (by simp) (adj_of_l1 (by decide))
    have h4 := h3.insert_of_adj (a := (1, 1, 1)) (b := (1, 0, 1)) (by simp) (adj_of_l1 (by decide))
    have h5 := h4.insert_of_adj (a := (1, 0, 1)) (b := (1, 0, 0)) (by simp) (adj_of_l1 (by decide))
    have h6 := h5.insert_of_adj (a := (1, 0, 0)) (b := (0, 0, 0)) (by simp) (adj_of_l1 (by decide))
    have h7 := h6.insert_of_adj (a := (1, 0, 0)) (b := (1, 1, 0)) (by simp) (adj_of_l1 (by decide))
    have heq : C = {(1, 1, 0), (0, 0, 0), (1, 0, 0), (1, 0, 1),
        (1, 1, 1), (0, 1, 1), (0, 0, 1), (0, 0, 2)} := by decide
    exact heq ▸ h7
  have hpos : IsPositiveOrthant C := by
    rw [isPositiveOrthant_iff]; intro c hc
    simp only [C, configFixLine534, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide⟩
  have horig : HasOriginCorner C := by
    rw [hasOriginCorner_iff]
    exact ⟨hpos, ⟨(0, 0, 0), by decide, rfl⟩, ⟨(0, 0, 0), by decide, rfl⟩,
      ⟨(0, 0, 0), by decide, rfl⟩⟩
  have hS_conn : IsConnected S := by
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (1 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 1)) (b := (1, 0, 1)) (by simp) (adj_of_l1 (by decide))
    have h2 := h1.insert_of_adj (a := (0, 0, 1)) (b := (0, 1, 1)) (by simp) (adj_of_l1 (by decide))
    have h3 := h2.insert_of_adj (a := (1, 0, 1)) (b := (1, 1, 1)) (by simp) (adj_of_l1 (by decide))
    have heq : S = {(1, 1, 1), (0, 1, 1), (1, 0, 1), (0, 0, 1)} := by decide
    exact heq ▸ h3
  have hS_clus : IsCluster C 1 S := by
    rw [isCluster_iff]
    refine ⟨fun c hc ↦ ?_, hS_conn, fun _ _ v hv _ ↦ ?_⟩
    · rw [mem_slice_iff]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl⟩
    · obtain ⟨hvC, hvz⟩ := (mem_slice_iff C 1 v).mp hv
      simp only [C, configFixLine534, Finset.mem_insert, Finset.mem_singleton] at hvC
      rcases hvC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (dsimp only at hvz; omega) | decide
  have h001_qc : IsQuasiCompactCell C (0, 0, 1) :=
    isQuasiCompactCell_zero_zero (by decide) (by decide)
  have hcol1 : ∀ cz : ℤ, 0 ≤ cz → cz ≤ 1 → (0, 0, cz) ∈ C := fun cz h1 h2 ↦ by
    have : cz = 0 ∨ cz = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have h101_qc : IsQuasiCompactCell C (1, 0, 1) :=
    isQuasiCompactCell_one_zero (by decide) hcol1 (by decide)
  have h011_qc : IsQuasiCompactCell C (0, 1, 1) :=
    isQuasiCompactCell_zero_one (by decide) hcol1 (by decide)
  have h002_qc : IsQuasiCompactCell C (0, 0, 2) :=
    isQuasiCompactCell_zero_zero (by decide) (by decide)
  have hm_nqc : ¬ IsQuasiCompactCell C m := fun h ↦ by
    have hmem : p ∈ C := (isQuasiCompactCell_iff C m).mp h p
      (by rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)]; decide)
      (by rw [isBelow_iff]; decide)
    exact absurd hmem (by decide)
  have hS_ext : IsExtremalCluster C 1 S := by
    rw [isExtremalCluster_iff]
    refine ⟨hS_clus, ⟨m, by decide, hm_nqc⟩, fun w hw hup ↦ ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h002_qc
    · exact absurd hup (by decide)
    · exact absurd hup (by decide)
    · exact absurd hup (by decide)
  have hS_fix : IsFixable C 1 S m := by
    rw [isFixable_iff]
    refine ⟨hS_clus, by decide, fun w hw _ hne ↦ ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h001_qc
    · exact h101_qc
    · exact h011_qc
    · exact absurd rfl hne
  have hm_na : IsNonarticulate C m := by
    rw [isNonarticulate_iff]
    refine ⟨by decide, ?_⟩
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (2 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 2)) (b := (0, 0, 1)) (by simp) (adj_of_l1 (by decide))
    have h2 := h1.insert_of_adj (a := (0, 0, 1)) (b := (0, 1, 1)) (by simp) (adj_of_l1 (by decide))
    have h3 := h2.insert_of_adj (a := (0, 0, 1)) (b := (1, 0, 1)) (by simp) (adj_of_l1 (by decide))
    have h4 := h3.insert_of_adj (a := (1, 0, 1)) (b := (1, 0, 0)) (by simp) (adj_of_l1 (by decide))
    have h5 := h4.insert_of_adj (a := (1, 0, 0)) (b := (0, 0, 0)) (by simp) (adj_of_l1 (by decide))
    have h6 := h5.insert_of_adj (a := (1, 0, 0)) (b := (1, 1, 0)) (by simp) (adj_of_l1 (by decide))
    have heq : C.erase m =
        {(1, 1, 0), (0, 0, 0), (1, 0, 0), (1, 0, 1), (0, 1, 1), (0, 0, 1), (0, 0, 2)} := by decide
    exact heq ▸ h6
  have hq_comp : IsCompactCell C q := by
    rw [isCompactCell_iff]; intro c hdom
    rw [dominates_iff_of_nonneg (by decide) (by decide) (by decide)] at hdom
    dsimp only [q] at hdom
    have : c = (0, 0, 0) := by ext <;> dsimp only <;> omega
    rw [this]; decide
  have hq_na : IsNonarticulate C q := by
    rw [isNonarticulate_iff]
    refine ⟨by decide, ?_⟩
    have h0 := isConnected_singleton ((0 : ℤ), (0 : ℤ), (2 : ℤ))
    have h1 := h0.insert_of_adj (a := (0, 0, 2)) (b := (0, 0, 1)) (by simp) (adj_of_l1 (by decide))
    have h2 := h1.insert_of_adj (a := (0, 0, 1)) (b := (0, 1, 1)) (by simp) (adj_of_l1 (by decide))
    have h3 := h2.insert_of_adj (a := (0, 1, 1)) (b := (1, 1, 1)) (by simp) (adj_of_l1 (by decide))
    have h4 := h3.insert_of_adj (a := (1, 1, 1)) (b := (1, 0, 1)) (by simp) (adj_of_l1 (by decide))
    have h5 := h4.insert_of_adj (a := (1, 0, 1)) (b := (1, 0, 0)) (by simp) (adj_of_l1 (by decide))
    have h6 := h5.insert_of_adj (a := (1, 0, 0)) (b := (1, 1, 0)) (by simp) (adj_of_l1 (by decide))
    have heq : C.erase q =
        {(1, 1, 0), (1, 0, 0), (1, 0, 1), (1, 1, 1), (0, 1, 1), (0, 0, 1), (0, 0, 2)} := by decide
    exact heq ▸ h6
  have hslide_qp : IsSlide C q p := by
    rw [isSlide_iff_dir]
    exact ⟨by decide, by decide, ((isNonarticulate_iff C q).mp hq_na).2,
      .posY, .posZ, by simp [Dir.perp_iff], by simp [q, p],
      by simp only [q, Dir.step_posZ]; decide,
      by simp only [q, Dir.step_posZ, Dir.step_posY]; decide⟩
  have hC₁_conn : IsConnected C₁ := (ValidMove.of_slide hslide_qp).isConnected_target
  have hspec : FixCaseIiiSpec C 1 S m p q := by
    rw [fixCaseIiiSpec_iff]
    refine ⟨hC_conn, hpos, hS_ext, hS_fix, hm_nqc, hm_na, fun w hw hnq ↦ ?_,
      by decide, by decide, by decide, by decide, fun _ ↦ by decide,
      Or.inl ⟨rfl, rfl⟩, by decide, by decide, by decide, fun z hz1 hz2 ↦ ?_, rfl⟩
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact absurd h001_qc hnq
      · exact absurd h101_qc hnq
      · exact absurd h011_qc hnq
      · decide
    · dsimp only [p] at hz1
      have hz1' : z = 1 := by omega
      subst hz1'; exact ⟨by decide, by decide⟩
  have hcut_002 : ∀ D : Config,
      (D = C₁.erase (0, 0, 1) ∨ D = insert (0, 0, 0) (C₁.erase (0, 0, 1))) → ¬ IsConnected D := by
    intro D hD
    have h2_in : (0, 0, 2) ∈ D := by rcases hD with rfl | rfl <;> decide
    have hm_in : m ∈ D := by rcases hD with rfl | rfl <;> decide
    refine not_isConnected_of_cut (fun c ↦ c = (0, 0, 2)) h2_in hm_in rfl (by decide) ?_
    intro a _ b hb hadj ha
    subst ha
    rw [adjacent_iff_l1Dist, l1Dist_eq_sum] at hadj
    rcases hD with rfl | rfl
    · have hEq : C₁.erase (0, 0, 1) =
          {(0, 1, 0), (1, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1), (0, 0, 2)} := by decide
      rw [hEq] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | (dsimp only at hadj; omega)
    · have hEq : insert (0, 0, 0) (C₁.erase (0, 0, 1)) =
          {(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 1, 0),
           (1, 0, 1), (0, 1, 1), (1, 1, 1), (0, 0, 2)} := by decide
      rw [hEq] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | (dsimp only at hadj; omega)
  have h001_art : IsArticulate C₁ (0, 0, 1) :=
    (isArticulate_iff C₁ (0, 0, 1)).mpr ⟨by decide, hcut_002 _ (Or.inl rfl)⟩
  have hno_slide : ¬ IsSlide C₁ (0, 0, 1) (0, 0, 0) :=
    fun hs ↦ ((isArticulate_iff C₁ (0, 0, 1)).mp h001_art).2 ((isSlide_iff_dir C₁ _ _).mp hs).2.2.1
  exact ⟨by decide, horig, hspec, hq_comp, hq_na, hslide_qp, hC₁_conn,
    h001_art, hno_slide, hcut_002 _ (Or.inr rfl)⟩

/-- **Parametric Height-`H` Column Obstruction Family**:
For every `H ≥ 3`, `towerConfig H` satisfies `HasOriginCorner` and `FixCaseIiiSpec` at
`m = (1, 1, 2)`, every tower cell `(0, 0, z)` (`0 ≤ z ≤ H`) is compact, and **every** interior
with `1 ≤ z < H` is **articulate**, proving that no local column-shift along `(0, 0, ·)` can
repair Algorithm 2 `Fix` when `m.1 = 1 ∧ m.2.1 = 1`. -/
theorem fix_column_obstruction_family (H : ℕ) (hH : 3 ≤ H) :
    let C := towerConfig H
    HasOriginCorner C ∧ FixCaseIiiSpec C 2 extremalClusterS8 (1, 1, 2) (0, 1, 1) (0, 0, 1) ∧
    (∀ z : ℕ, z ≤ H → IsCompactCell C (0, 0, (z : ℤ))) ∧
    ∀ z : ℕ, 1 ≤ z → z < H → IsArticulate C (0, 0, (z : ℤ)) := by
  intro C
  obtain ⟨horig, hspec, hcomp, _, hq_art, _, _⟩ := towerConfig_core H
  refine ⟨horig, hspec, hcomp, fun z hz1 hz2 ↦ ?_⟩
  by_cases hz_eq1 : z = 1
  · subst hz_eq1; exact hq_art
  · have hz_ge2 : 2 ≤ z := by omega
    have hz_mem : (0, 0, (z : ℤ)) ∈ C := by
      rw [mem_towerConfig_iff]
      by_cases hz_eq2 : z = 2
      · subst hz_eq2; exact Or.inl (by decide)
      · exact Or.inr ⟨z, by omega, by omega, rfl⟩
    rw [isArticulate_iff]
    refine ⟨hz_mem, not_isConnected_of_cut (fun c ↦ (z : ℤ) < c.2.2)
      (v := (0, 0, (H : ℤ))) (w := (0, 0, 0))
      (Finset.mem_erase.mpr ⟨by simp [Prod.ext_iff]; omega,
        (mem_towerConfig_iff H _).mpr (Or.inr ⟨H, hH, le_rfl, rfl⟩)⟩)
      (Finset.mem_erase.mpr ⟨by simp [Prod.ext_iff]; omega,
        (mem_towerConfig_iff H _).mpr (Or.inl (by decide))⟩)
      (by dsimp only; omega) (by dsimp only; omega) ?_⟩
    intro a ha b hb hadj ha_gt
    have haC : a ∈ C := Finset.mem_of_mem_erase ha
    have hbC : b ∈ C := Finset.mem_of_mem_erase hb
    have hbz_ne : b ≠ (0, 0, (z : ℤ)) := (Finset.mem_erase.mp hb).1
    -- Every cell of `C` with `c.2.2 > z ≥ 2` is of the form `(0, 0, za)` with `za ≥ z + 1 ≥ 3`.
    have ha_col : a.1 = 0 ∧ a.2.1 = 0 := by
      rcases (mem_towerConfig_iff H a).mp haC with h1 | ⟨_, _, _, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only at ha_gt; omega)
      · exact ⟨rfl, rfl⟩
    rw [adjacent_iff_l1Dist, l1Dist_eq_sum] at hadj
    -- Any neighbor `b ∈ C.erase (0, 0, z)` of `(0, 0, a.2.2)` (`a.2.2 ≥ 3`) satisfies `b.2.2 > z`.
    rcases (mem_towerConfig_iff H b).mp hbC with h1 | ⟨zb, hzb1, _, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        dsimp only at ha_gt hadj
        try omega
      -- Only `(0, 0, 2)` when `z = 2` is at distance 1 from `(0, 0, 3)`, excluded by `hbz_ne`.
      have : z = 2 := by omega
      subst this
      exact absurd rfl hbz_ne
    · dsimp only at hadj ⊢
      by_cases hzb_eq : zb = z
      · subst hzb_eq; exact absurd rfl hbz_ne
      · omega

/-! ### Section 5: Refutation of Lemma 5 / Algorithm 1 `Compactify` (`main.tex:320-342, 633-635`) -/

/-- **Refutation of Lemma 5 (`main.tex:633-635`) and Algorithm 1
(`Compactify`, `main.tex:320-342`)**:
On the 14-module configuration `C₁₄ = towerConfig 8`, all standing hypotheses hold
(`HasOriginCorner`, `IsConnected`), all 6 musketeers
`M₆ = [(0, 0, 8), (0, 0, 7), (0, 0, 6), (0, 0, 5), (0, 0, 4), (0, 0, 3)]` are **already** compact
and form a verified peelable 6-musketeer sequence (`IsPeelableMusketeers C₁₄ M₆`) directly above
the extremal cluster `S₈` at `z = 2`, and `m = (1, 1, 2)` is the unique non-quasi-compact module
in `S₈` (with lower neighbor `(1, 1, 1)`, so `Lower` performs 0 moves and `m` is the unique
straggler). Consequently Algorithm 1 line 332 directly invokes `Fix((1, 1, 2))`, whose line 532
attempts to move the compact yet articulate module `q = (0, 0, 1)` to `p = (0, 1, 1)`, failing
`IsMovable` and disconnecting `(0, 0, 0)`. -/
theorem lem_compactify_refuted :
    let C₁₄ := towerConfig 8
    let M₆ : List Cell := [(0, 0, 8), (0, 0, 7), (0, 0, 6), (0, 0, 5), (0, 0, 4), (0, 0, 3)]
    C₁₄.card = 14 ∧ HasOriginCorner C₁₄ ∧
    M₆.length = 6 ∧ IsPeelableMusketeers C₁₄ M₆ ∧
    (∀ c ∈ C₁₄, 2 < c.2.2 → IsCompactCell C₁₄ c) ∧
    FixCaseIiiSpec C₁₄ 2 extremalClusterS8 (1, 1, 2) (0, 1, 1) (0, 0, 1) ∧
    IsCompactCell C₁₄ (0, 0, 1) ∧ IsArticulate C₁₄ (0, 0, 1) ∧
    ¬ IsMovable C₁₄ (0, 0, 1) ∧
    ¬ IsConnected (insert (0, 1, 1) (C₁₄.erase (0, 0, 1))) := by
  intro C₁₄ M₆
  obtain ⟨horig, hspec, hcomp, hq_comp, hq_art, hq_nmv, hdisc⟩ := towerConfig_core 8
  -- Each peel step `towerConfig k` has `(0, 0, k)` on the outer boundary and nonarticulate.
  have hpeel_step : ∀ k : ℕ, 3 ≤ k →
      IsOuterBoundary (towerConfig k) (0, 0, (k : ℤ)) ∧
      IsNonarticulate (towerConfig k) (0, 0, (k : ℤ)) ∧
      (towerConfig k).erase (0, 0, (k : ℤ)) = towerConfig (k - 1) := by
    intro k hk
    have hmem : (0, 0, (k : ℤ)) ∈ towerConfig k :=
      (mem_towerConfig_iff k _).mpr (Or.inr ⟨k, hk, le_rfl, rfl⟩)
    have her : (towerConfig k).erase (0, 0, (k : ℤ)) = towerConfig (k - 1) := by
      ext c
      simp only [Finset.mem_erase, mem_towerConfig_iff]
      constructor
      · rintro ⟨hne, h1 | ⟨z, hz1, hz2, rfl⟩⟩
        · exact Or.inl h1
        · have hzk : z ≠ k := fun h ↦ hne (by rw [h])
          exact Or.inr ⟨z, hz1, by omega, rfl⟩
      · rintro (h1 | ⟨z, hz1, hz2, rfl⟩)
        · refine ⟨?_, Or.inl h1⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Prod.ext_iff] <;> omega
        · exact ⟨by simp [Prod.ext_iff]; omega, Or.inr ⟨z, hz1, by omega, rfl⟩⟩
    have hout : IsOuterBoundary (towerConfig k) (0, 0, (k : ℤ)) := by
      rw [isOuterBoundary_iff]
      refine ⟨hmem, (1, 0, (k : ℤ)), adj_dx, ?_⟩
      -- Walk `(1, 0, k) → (2, 0, k)` where every cell of `towerConfig k` has `x ≤ 1 < 2`.
      have hgt2 : ∀ c ∈ towerConfig k, c.1 < (2 : ℤ) := by
        intro c hc
        rcases (mem_towerConfig_iff k c).mp hc with h1 | ⟨_, _, _, rfl⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · dsimp only; omega
      have h1not : (1, 0, (k : ℤ)) ∉ towerConfig k := by
        intro h
        rcases (mem_towerConfig_iff k _).mp h with h1 | ⟨_, _, _, h2⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
            have := congrArg (fun c : Cell ↦ c.2.2) h2 <;> dsimp only at this <;> omega
        · have := congrArg Prod.fst h2; dsimp only at this; omega
      have h2unb : InUnboundedComp (towerConfig k) (2, 0, (k : ℤ)) :=
        InUnboundedComp.of_gt_max_x hgt2
      exact h2unb.of_sameEmptyComp
        (SameEmptyComp.of_adj h2unb.notMem h1not (adj_dx (x := 1) (y := 0) (z := (k : ℤ))).symm)
    have hna : IsNonarticulate (towerConfig k) (0, 0, (k : ℤ)) := by
      rw [isNonarticulate_iff, her]
      exact ⟨hmem, ((fixCaseIiiSpec_iff _ _ _ _ _ _).mp (towerConfig_core (k - 1)).2.1).1⟩
    exact ⟨hout, hna, her⟩
  have hpeel : IsPeelableMusketeers C₁₄ M₆ := by
    obtain ⟨o8, n8, e8⟩ := hpeel_step 8 (by omega)
    obtain ⟨o7, n7, e7⟩ := hpeel_step 7 (by omega)
    obtain ⟨o6, n6, e6⟩ := hpeel_step 6 (by omega)
    obtain ⟨o5, n5, e5⟩ := hpeel_step 5 (by omega)
    obtain ⟨o4, n4, e4⟩ := hpeel_step 4 (by omega)
    obtain ⟨o3, n3, _⟩ := hpeel_step 3 (by omega)
    dsimp only [C₁₄, M₆]
    rw [isPeelableMusketeers_cons]; refine ⟨o8, n8, ?_⟩
    rw [show (towerConfig 8).erase (0, 0, 8) = towerConfig 7 from e8]
    rw [isPeelableMusketeers_cons]; refine ⟨o7, n7, ?_⟩
    rw [show (towerConfig 7).erase (0, 0, 7) = towerConfig 6 from e7]
    rw [isPeelableMusketeers_cons]; refine ⟨o6, n6, ?_⟩
    rw [show (towerConfig 6).erase (0, 0, 6) = towerConfig 5 from e6]
    rw [isPeelableMusketeers_cons]; refine ⟨o5, n5, ?_⟩
    rw [show (towerConfig 5).erase (0, 0, 5) = towerConfig 4 from e5]
    rw [isPeelableMusketeers_cons]; refine ⟨o4, n4, ?_⟩
    rw [show (towerConfig 4).erase (0, 0, 4) = towerConfig 3 from e4]
    rw [isPeelableMusketeers_cons]
    exact ⟨o3, n3, isPeelableMusketeers_nil _⟩
  have habove_comp : ∀ c ∈ C₁₄, 2 < c.2.2 → IsCompactCell C₁₄ c := by
    intro c hc hcz
    rcases (mem_towerConfig_iff 8 c).mp hc with h1 | ⟨z, _, hz2, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at hcz; omega)
    · exact hcomp z hz2
  exact ⟨towerConfig_card 8 (by omega), horig, rfl, hpeel, habove_comp, hspec,
    hq_comp, hq_art, hq_nmv, hdisc⟩


end Papers.arxiv_2507_04170
