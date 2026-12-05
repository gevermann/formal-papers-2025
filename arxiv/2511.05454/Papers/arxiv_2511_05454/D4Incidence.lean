module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, "Finite groupoids of
   configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$", arXiv:2511.05454,
   https://arxiv.org/abs/2511.05454. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_05454/README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2511_05454.GroupoidBackground

import PaperLib.LinearAlgebra.Projectivization.Subspace
import Mathlib.Data.Set.Card

/-!
# The $D_4$ (Reye) Configuration: Lines, Points, Incidence, and Connectedness

First part of Section 3 of Kettinger (arXiv:2511.05454) over arbitrary fields $K$ under standard
Lean axioms:

* The $16$ lines $L_0, \dots, L_{15}$ in $\mathbb{P}^3_K$ (with $\mathbf{L}_{11}$ repaired to first
  row $(1, 0, 1, 1)$) and the $12$ quadruple points labeled by
  $\{A, B, C\} \oplus (\mathbb{Z}/2\mathbb{Z})^2$.
* Verification of the $(12_4, 16_3)$ incidence structure and the bijection between the $16$ lines
  and zero-sum triples $\{A + g_A, B + g_B, C + g_C\}$ with $g_A + g_B + g_C = 0$.
* Two common skew lines for every distinct pair of $D_4$ lines and connectedness of the groupoid.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix OnePoint
open CategoryTheory

/-! ### The $16$ Lines of the $D_4$ Configuration -/

section D4Lines

/-- First spanning row family (indexed by `Fin 4`) of the $16$ $D_4$ lines. -/
def d4FirstRow (q : Fin 4) : Fin 4 → ℤ :=
  match q with
  | 0 => ![0, 0, 0, 1]
  | 1 => ![1, 1, 0, 1]
  | 2 => ![1, 0, 1, 1]
  | 3 => ![0, 1, 1, 1]

/-- Definitional unfolding of `d4FirstRow`. -/
theorem d4FirstRow_def (q : Fin 4) :
    d4FirstRow q = match q with
      | 0 => ![0, 0, 0, 1]
      | 1 => ![1, 1, 0, 1]
      | 2 => ![1, 0, 1, 1]
      | 3 => ![0, 1, 1, 1] := by rfl

/-- Second spanning row family (indexed by `Fin 4`) of the $16$ $D_4$ lines. -/
def d4SecondRow (r : Fin 4) : Fin 4 → ℤ :=
  match r with
  | 0 => ![0, 0, 1, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![1, 0, 0, 0]
  | 3 => ![1, 1, 1, 2]

/-- Definitional unfolding of `d4SecondRow`. -/
theorem d4SecondRow_def (r : Fin 4) :
    d4SecondRow r = match r with
      | 0 => ![0, 0, 1, 0]
      | 1 => ![0, 1, 0, 0]
      | 2 => ![1, 0, 0, 0]
      | 3 => ![1, 1, 1, 2] := by rfl

/-- Integer spanning vectors for the $16$ lines $\mathbf{L}_0, \dots, \mathbf{L}_{15}$ of the
$D_4$ configuration, with repaired first row `(1, 0, 1, 1)` for $\mathbf{L}_{11}$. -/
def d4RowVec (i : Fin 16) (r : Fin 2) : Fin 4 → ℤ :=
  match r with
  | 0 => d4FirstRow ⟨i.1 / 4, by omega⟩
  | 1 => d4SecondRow ⟨i.1 % 4, by omega⟩

/-- Definitional unfolding of `d4RowVec`. -/
theorem d4RowVec_def (i : Fin 16) (r : Fin 2) :
    d4RowVec i r = match r with
      | 0 => d4FirstRow ⟨i.1 / 4, by omega⟩
      | 1 => d4SecondRow ⟨i.1 % 4, by omega⟩ := by rfl

/-- Explicit spanning vectors for the $6$ lines `{1, 4, 8, 10, 14, 15}` of Remark 2. -/
theorem d4RowVec_six_eq :
    d4RowVec 1 0 = ![0, 0, 0, 1] ∧ d4RowVec 1 1 = ![0, 1, 0, 0] ∧
    d4RowVec 4 0 = ![1, 1, 0, 1] ∧ d4RowVec 4 1 = ![0, 0, 1, 0] ∧
    d4RowVec 8 0 = ![1, 0, 1, 1] ∧ d4RowVec 8 1 = ![0, 0, 1, 0] ∧
    d4RowVec 10 0 = ![1, 0, 1, 1] ∧ d4RowVec 10 1 = ![1, 0, 0, 0] ∧
    d4RowVec 14 0 = ![0, 1, 1, 1] ∧ d4RowVec 14 1 = ![1, 0, 0, 0] ∧
    d4RowVec 15 0 = ![0, 1, 1, 1] ∧ d4RowVec 15 1 = ![1, 1, 1, 2] := by
  decide

private lemma intCast_ne_zero_of_natAbs_eq_one {K : Type*} [Field K] {n : ℤ}
    (h : n.natAbs = 1) : (n : K) ≠ 0 := by
  rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> simp

private lemma linearIndependent_cast_of_minor {K : Type*} [Field K] {u v : Fin 4 → ℤ}
    (h : ∃ a b : Fin 4, (u a * v b - u b * v a).natAbs = 1) :
    LinearIndependent K ![(fun j ↦ (u j : K)), (fun j ↦ (v j : K))] := by
  obtain ⟨a, b, hab⟩ := h
  have hdet : (u a : K) * (v b : K) - (u b : K) * (v a : K) ≠ 0 := by
    have hcast := intCast_ne_zero_of_natAbs_eq_one (K := K) hab
    push_cast at hcast
    exact hcast
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have ha : c 0 * (u a : K) + c 1 * (v a : K) = 0 := by
    simpa [Fin.sum_univ_two] using congrFun hc a
  have hb : c 0 * (u b : K) + c 1 * (v b : K) = 0 := by
    simpa [Fin.sum_univ_two] using congrFun hc b
  have hc0 : c 0 * ((u a : K) * (v b : K) - (u b : K) * (v a : K)) = 0 := by
    linear_combination (v b : K) * ha - (v a : K) * hb
  have hc1 : c 1 * ((u a : K) * (v b : K) - (u b : K) * (v a : K)) = 0 := by
    linear_combination -(u b : K) * ha + (u a : K) * hb
  have h0 : c 0 = 0 := (mul_eq_zero.mp hc0).resolve_right hdet
  have h1 : c 1 = 0 := (mul_eq_zero.mp hc1).resolve_right hdet
  intro k
  fin_cases k <;> assumption

private lemma d4RowVec_has_unit_minor :
    ∀ i : Fin 16, ∃ a b : Fin 4,
      (d4RowVec i 0 a * d4RowVec i 1 b - d4RowVec i 0 b * d4RowVec i 1 a).natAbs = 1 := by
  decide

/-- The $i$-th parametrized $D_4$ line in $\mathbb{P}^3_K$ (`i : Fin 16`). -/
def d4ParamLine (K : Type*) [Field K] (i : Fin 16) : ParamLine K where
  p₀ j := (d4RowVec i 0 j : K)
  p₁ j := (d4RowVec i 1 j : K)
  linIndep := linearIndependent_cast_of_minor (d4RowVec_has_unit_minor i)

/-- First spanning vector of `d4ParamLine K i`. -/
@[simp]
theorem d4ParamLine_p₀ (K : Type*) [Field K] (i : Fin 16) (j : Fin 4) :
    (d4ParamLine K i).p₀ j = (d4RowVec i 0 j : K) := by rfl

/-- Second spanning vector of `d4ParamLine K i`. -/
@[simp]
theorem d4ParamLine_p₁ (K : Type*) [Field K] (i : Fin 16) (j : Fin 4) :
    (d4ParamLine K i).p₁ j = (d4RowVec i 1 j : K) := by rfl

/-- The $i$-th projective $D_4$ line $L_i \subseteq \mathbb{P}^3_K$ (`i : Fin 16`). -/
abbrev d4Line (K : Type*) [Field K] (i : Fin 16) : ProjLine K :=
  (d4ParamLine K i).line

/-- Definitional unfolding of `d4Line`. -/
theorem d4Line_def (K : Type*) [Field K] (i : Fin 16) :
    d4Line K i = (d4ParamLine K i).line := by rfl

/-- The set $\mathcal{L}$ of the $16$ projective lines of the $D_4$ configuration. -/
def d4LineSet (K : Type*) [Field K] : Set (ProjLine K) :=
  Set.range (d4Line K)

/-- Definitional unfolding of `d4LineSet`. -/
theorem d4LineSet_def (K : Type*) [Field K] :
    d4LineSet K = Set.range (d4Line K) := by rfl

/-- Every `d4Line K i` lies in `d4LineSet K`. -/
@[simp]
theorem d4Line_mem_d4LineSet (K : Type*) [Field K] (i : Fin 16) :
    d4Line K i ∈ d4LineSet K := ⟨i, rfl⟩

private def det4Z (a b c d : Fin 4 → ℤ) : ℤ :=
  a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) +
    b 3 * (c 1 * d 2 - c 2 * d 1)) - a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) -
    b 2 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 2 - c 2 * d 0)) +
  a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) +
    b 3 * (c 0 * d 1 - c 1 * d 0)) - a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) -
    b 1 * (c 0 * d 2 - c 2 * d 0) + b 2 * (c 0 * d 1 - c 1 * d 0))

private lemma det4Z_eq (a b c d : Fin 4 → ℤ) : det4 a b c d = det4Z a b c d := by
  rw [det4_eq]; rfl

private lemma det4_eq_zero_of_mem_span_pair {K : Type*} [Field K] {u₀ u₁ v : Fin 4 → K}
    (w : Fin 4 → K) (hv : v ∈ Submodule.span K {u₀, u₁}) : det4 u₀ u₁ v w = 0 := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
  simp only [det4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma d4RowVec_distinct_minor :
    ∀ i k : Fin 16, i ≠ k → ∃ (r : Fin 2) (c : Fin 4),
      (det4Z (d4RowVec i 0) (d4RowVec i 1) (d4RowVec k r)
        (fun j ↦ if j = c then 1 else 0)).natAbs = 1 := by
  decide

/-- The $16$ lines `d4Line K i` (`i : Fin 16`) are pairwise distinct in $\mathbb{P}^3_K$. -/
theorem d4Lines_injective (K : Type*) [Field K] : Function.Injective (d4Line K) := by
  intro i k hik
  by_contra hne
  obtain ⟨r, c, hdet⟩ := d4RowVec_distinct_minor i k hne
  rw [← det4Z_eq] at hdet
  have hcast : det4 ((d4ParamLine K i).p₀) ((d4ParamLine K i).p₁)
      (fun j ↦ (d4RowVec k r j : K)) (fun j ↦ ((if j = c then (1 : ℤ) else 0 : ℤ) : K)) ≠ 0 := by
    have h0 := intCast_ne_zero_of_natAbs_eq_one (K := K) hdet
    change Int.castRingHom K (det4 (d4RowVec i 0) (d4RowVec i 1) (d4RowVec k r)
      (fun j ↦ if j = c then 1 else 0)) ≠ 0 at h0
    rwa [det4_map] at h0
  have hmem : (fun j ↦ (d4RowVec k r j : K)) ∈ (d4Line K i).coe.submodule := by
    rw [hik, d4Line_def, ParamLine.line_submodule]
    fin_cases r
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  rw [d4Line_def, ParamLine.line_submodule] at hmem
  exact hcast (det4_eq_zero_of_mem_span_pair _ hmem)

/-- The configuration `d4LineSet K` has cardinality $16$. -/
theorem d4LineSet_card (K : Type*) [Field K] : Nat.card (d4LineSet K) = 16 := by
  rw [d4LineSet_def, Nat.card_range_of_injective (d4Lines_injective K), Nat.card_fin]

/-- Any `Fintype` instance on `d4LineSet K` has cardinality $16$. -/
theorem d4LineSet_fintypeCard (K : Type*) [Field K] [Fintype (d4LineSet K)] :
    Fintype.card (d4LineSet K) = 16 := by
  rw [← Nat.card_eq_fintype_card, d4LineSet_card K]

end D4Lines

/-! ### The $12$ Points and $(12_4, 16_3)$ Incidence -/

section D4PointsAndIncidence

/-- Integer homogeneous coordinate vectors for the $12$ quadruple points of $D_4$, indexed by
`Fin 3 × (ZMod 2 × ZMod 2)` corresponding to $\{A, B, C\} \oplus (\mathbb{Z}/2\mathbb{Z})^2$. -/
def d4PointVec (p : Fin 3 × (ZMod 2 × ZMod 2)) : Fin 4 → ℤ :=
  match p.1 with
  | 0 =>
    if p.2.1 = 0 then (if p.2.2 = 0 then ![0, 0, 0, 1] else ![1, 0, 1, 1])
    else (if p.2.2 = 0 then ![0, 1, 1, 1] else ![1, 1, 0, 1])
  | 1 =>
    if p.2.1 = 0 then (if p.2.2 = 0 then ![0, 0, 1, 0] else ![1, 0, 0, 0])
    else (if p.2.2 = 0 then ![0, 1, 0, 0] else ![1, 1, 1, 2])
  | 2 =>
    if p.2.1 = 0 then (if p.2.2 = 0 then ![0, 0, 1, 1] else ![1, 0, 0, 1])
    else (if p.2.2 = 0 then ![0, 1, 0, 1] else ![1, 1, 1, 1])

/-- Definitional unfolding of `d4PointVec`. -/
theorem d4PointVec_def (p : Fin 3 × (ZMod 2 × ZMod 2)) :
    d4PointVec p = match p.1 with
      | 0 =>
        if p.2.1 = 0 then (if p.2.2 = 0 then ![0, 0, 0, 1] else ![1, 0, 1, 1])
        else (if p.2.2 = 0 then ![0, 1, 1, 1] else ![1, 1, 0, 1])
      | 1 =>
        if p.2.1 = 0 then (if p.2.2 = 0 then ![0, 0, 1, 0] else ![1, 0, 0, 0])
        else (if p.2.2 = 0 then ![0, 1, 0, 0] else ![1, 1, 1, 2])
      | 2 =>
        if p.2.1 = 0 then (if p.2.2 = 0 then ![0, 0, 1, 1] else ![1, 0, 0, 1])
        else (if p.2.2 = 0 then ![0, 1, 0, 1] else ![1, 1, 1, 1]) := by rfl

/-- For $i = 0$, the first spanning row equals `d4PointVec (0, (0, 0))`. -/
theorem d4RowVec_zero_zero : d4RowVec 0 0 = d4PointVec (0, (0, 0)) := by decide

/-- For $i = 1$, the first spanning row equals `d4PointVec (0, (0, 0))`. -/
theorem d4RowVec_one_zero : d4RowVec 1 0 = d4PointVec (0, (0, 0)) := by decide

/-- For $i = 0$, the second spanning row equals `d4PointVec (1, (0, 0))`. -/
theorem d4RowVec_zero_one : d4RowVec 0 1 = d4PointVec (1, (0, 0)) := by decide

/-- For $i = 1$, the second spanning row equals `d4PointVec (1, (1, 0))`. -/
theorem d4RowVec_one_one : d4RowVec 1 1 = d4PointVec (1, (1, 0)) := by decide

/-- For $i = 0$, the sum of the two spanning rows equals `d4PointVec (2, (0, 0))`. -/
theorem d4RowVec_zero_add : d4RowVec 0 0 + d4RowVec 0 1 = d4PointVec (2, (0, 0)) := by decide

/-- For $i = 1$, the sum of the two spanning rows equals `d4PointVec (2, (1, 0))`. -/
theorem d4RowVec_one_add : d4RowVec 1 0 + d4RowVec 1 1 = d4PointVec (2, (1, 0)) := by decide

private lemma d4PointVec_has_unit_entry :
    ∀ p : Fin 3 × (ZMod 2 × ZMod 2), ∃ j : Fin 4, (d4PointVec p j).natAbs = 1 := by
  decide

/-- The cast coordinate vector `(fun j ↦ (d4PointVec p j : K))` is nonzero over any field `K`. -/
theorem d4PointVec_cast_ne_zero (K : Type*) [Field K] (p : Fin 3 × (ZMod 2 × ZMod 2)) :
    (fun j ↦ (d4PointVec p j : K)) ≠ 0 := by
  obtain ⟨j, hj⟩ := d4PointVec_has_unit_entry p
  intro h0
  exact intCast_ne_zero_of_natAbs_eq_one (K := K) hj (congrFun h0 j)

/-- The $12$ quadruple points of the $D_4$ configuration in $\mathbb{P}^3_K$. -/
def d4Point (K : Type*) [Field K] (p : Fin 3 × (ZMod 2 × ZMod 2)) : ℙ K (Fin 4 → K) :=
  Projectivization.mk K (fun j ↦ (d4PointVec p j : K)) (d4PointVec_cast_ne_zero K p)

/-- Definitional unfolding of `d4Point`. -/
theorem d4Point_def (K : Type*) [Field K] (p : Fin 3 × (ZMod 2 × ZMod 2)) :
    d4Point K p = Projectivization.mk K (fun j ↦ (d4PointVec p j : K))
      (d4PointVec_cast_ne_zero K p) := by rfl

/-- The set of $12$ quadruple points of the $D_4$ configuration in $\mathbb{P}^3_K$. -/
def d4PointSet (K : Type*) [Field K] : Set (ℙ K (Fin 4 → K)) :=
  Set.range (d4Point K)

/-- Definitional unfolding of `d4PointSet`. -/
theorem d4PointSet_def (K : Type*) [Field K] :
    d4PointSet K = Set.range (d4Point K) := by rfl

private lemma d4PointVec_distinct_minor :
    ∀ p₁ p₂ : Fin 3 × (ZMod 2 × ZMod 2), p₁ ≠ p₂ → ∃ a b : Fin 4,
      (d4PointVec p₁ a * d4PointVec p₂ b - d4PointVec p₁ b * d4PointVec p₂ a).natAbs = 1 := by
  decide

/-- The $12$ points `d4Point K p` are pairwise distinct in $\mathbb{P}^3_K$. -/
theorem d4Points_injective (K : Type*) [Field K] : Function.Injective (d4Point K) := by
  intro p₁ p₂ hp
  by_contra hne
  obtain ⟨a, b, hmin⟩ := d4PointVec_distinct_minor p₁ p₂ hne
  rw [d4Point_def, d4Point_def, Projectivization.mk_eq_mk_iff] at hp
  obtain ⟨u, hu⟩ := hp
  have ha : (u : K) * (d4PointVec p₂ a : K) = (d4PointVec p₁ a : K) := by
    simpa [Units.smul_def] using congrFun hu a
  have hb : (u : K) * (d4PointVec p₂ b : K) = (d4PointVec p₁ b : K) := by
    simpa [Units.smul_def] using congrFun hu b
  have hzero : (d4PointVec p₁ a : K) * (d4PointVec p₂ b : K) -
      (d4PointVec p₁ b : K) * (d4PointVec p₂ a : K) = 0 := by
    rw [← ha, ← hb]; ring
  have hne0 := intCast_ne_zero_of_natAbs_eq_one (K := K) hmin
  push_cast at hne0
  exact hne0 hzero

/-- The $12$-point set `d4PointSet K` has cardinality $12$. -/
theorem d4PointSet_card (K : Type*) [Field K] : Nat.card (d4PointSet K) = 12 := by
  rw [d4PointSet_def, Nat.card_range_of_injective (d4Points_injective K),
    Nat.card_prod, Nat.card_fin, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]

/-- $(\mathbb{Z}/2\mathbb{Z})^2$-label `g_A` for each row family `q : Fin 4`. -/
def d4TagA (q : Fin 4) : ZMod 2 × ZMod 2 :=
  match q with
  | 0 => (0, 0)
  | 1 => (1, 1)
  | 2 => (0, 1)
  | 3 => (1, 0)

/-- Definitional unfolding of `d4TagA`. -/
theorem d4TagA_def (q : Fin 4) :
    d4TagA q = match q with
      | 0 => (0, 0)
      | 1 => (1, 1)
      | 2 => (0, 1)
      | 3 => (1, 0) := by rfl

/-- $(\mathbb{Z}/2\mathbb{Z})^2$-label `g_B` for each column family `r : Fin 4`. -/
def d4TagB (r : Fin 4) : ZMod 2 × ZMod 2 :=
  match r with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (1, 1)

/-- Definitional unfolding of `d4TagB`. -/
theorem d4TagB_def (r : Fin 4) :
    d4TagB r = match r with
      | 0 => (0, 0)
      | 1 => (1, 0)
      | 2 => (0, 1)
      | 3 => (1, 1) := by rfl

/-- The $(\mathbb{Z}/2\mathbb{Z})^2$-labeling `(g_A, g_B, g_C)` of each $D_4$ line `i : Fin 16`. -/
def d4LineLabel (i : Fin 16) : Fin 3 → ZMod 2 × ZMod 2
  | 0 => d4TagA ⟨i.1 / 4, by omega⟩
  | 1 => d4TagB ⟨i.1 % 4, by omega⟩
  | 2 => d4TagA ⟨i.1 / 4, by omega⟩ + d4TagB ⟨i.1 % 4, by omega⟩

/-- Definitional unfolding of `d4LineLabel`. -/
theorem d4LineLabel_def (i : Fin 16) :
    d4LineLabel i = fun
      | 0 => d4TagA ⟨i.1 / 4, by omega⟩
      | 1 => d4TagB ⟨i.1 % 4, by omega⟩
      | 2 => d4TagA ⟨i.1 / 4, by omega⟩ + d4TagB ⟨i.1 % 4, by omega⟩ := by rfl

/-- Every line label satisfies $g_A + g_B + g_C = 0$ in $(\mathbb{Z}/2\mathbb{Z})^2$. -/
theorem d4LineLabel_sum_zero (i : Fin 16) :
    d4LineLabel i 0 + d4LineLabel i 1 + d4LineLabel i 2 = 0 := by
  revert i; decide

private def d4LineLabelCoeffs (i : Fin 16) (tag : Fin 3) : ℤ × ℤ :=
  match tag with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 =>
    match (i.1 / 4, i.1 % 4) with
    | (0, 3) | (1, 3) | (2, 3) | (3, 3) => (-1, 1)
    | (0, 0) | (0, 1) | (0, 2) | (1, 0) | (2, 1) | (3, 2) => (1, 1)
    | _ => (1, -1)

private lemma d4LineLabelCoeffs_spec :
    ∀ (i : Fin 16) (tag : Fin 3),
      (d4LineLabelCoeffs i tag).1 • d4RowVec i 0 +
        (d4LineLabelCoeffs i tag).2 • d4RowVec i 1 =
        d4PointVec (tag, d4LineLabel i tag) := by
  decide

private lemma d4_noninc_det_minor :
    ∀ (i : Fin 16) (tag : Fin 3) (g : ZMod 2 × ZMod 2),
      d4LineLabel i tag ≠ g → ∃ c : Fin 4,
        (det4Z (d4RowVec i 0) (d4RowVec i 1) (d4PointVec (tag, g))
          (fun j ↦ if j = c then 1 else 0)).natAbs = 1 := by
  decide

/-- Incidence characterization: `(tag, g)` lies on `d4Line K i` iff `d4LineLabel i tag = g`. -/
theorem d4_incidence_iff (K : Type*) [Field K] (i : Fin 16) (tag : Fin 3)
    (g : ZMod 2 × ZMod 2) : d4Point K (tag, g) ∈ d4Line K i ↔ d4LineLabel i tag = g := by
  rw [d4Point_def, ← Projectivization.mem_coe_line,
    ← Projectivization.Subspace.mem_submodule_iff (d4Line K i).coe]
  change (fun j ↦ (d4PointVec (tag, g) j : K)) ∈ (d4Line K i).coe.submodule ↔ _
  rw [d4Line_def, ParamLine.line_submodule]
  constructor
  · intro hmem
    by_contra hne
    obtain ⟨c, hc⟩ := d4_noninc_det_minor i tag g hne
    rw [← det4Z_eq] at hc
    have hcast : det4 (d4ParamLine K i).p₀ (d4ParamLine K i).p₁
        (fun j ↦ (d4PointVec (tag, g) j : K))
        (fun j ↦ ((if j = c then (1 : ℤ) else 0 : ℤ) : K)) ≠ 0 := by
      have h0 := intCast_ne_zero_of_natAbs_eq_one (K := K) hc
      change Int.castRingHom K (det4 (d4RowVec i 0) (d4RowVec i 1) (d4PointVec (tag, g))
        (fun j ↦ if j = c then 1 else 0)) ≠ 0 at h0
      rwa [det4_map] at h0
    exact hcast (det4_eq_zero_of_mem_span_pair _ hmem)
  · rintro rfl
    have hvec := d4LineLabelCoeffs_spec i tag
    have hlin : (fun j ↦ (d4PointVec (tag, d4LineLabel i tag) j : K)) =
        ((d4LineLabelCoeffs i tag).1 : K) • (d4ParamLine K i).p₀ +
          ((d4LineLabelCoeffs i tag).2 : K) • (d4ParamLine K i).p₁ := by
      ext j
      have hj := congrFun hvec j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      rw [d4ParamLine_p₀, d4ParamLine_p₁]
      simpa using congrArg (Int.cast : ℤ → K) hj.symm
    rw [hlin]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- Each of the $16$ $D_4$ lines contains exactly $3$ of the $12$ quadruple points. -/
theorem d4_three_points_per_line (K : Type*) [Field K] (i : Fin 16) :
    { p : Fin 3 × (ZMod 2 × ZMod 2) | d4Point K p ∈ d4Line K i }.ncard = 3 := by
  have hset : { p : Fin 3 × (ZMod 2 × ZMod 2) | d4Point K p ∈ d4Line K i } =
      Set.range (fun t : Fin 3 ↦ (t, d4LineLabel i t)) := by
    ext ⟨t, g⟩
    simp [d4_incidence_iff, eq_comm]
  rw [hset, Set.ncard_range_of_injective (fun t₁ t₂ h ↦ congrArg Prod.fst h), Nat.card_fin]

/-- Each of the $12$ quadruple points lies on exactly $4$ of the $16$ $D_4$ lines. -/
theorem d4_four_lines_per_point (K : Type*) [Field K] (p : Fin 3 × (ZMod 2 × ZMod 2)) :
    { i : Fin 16 | d4Point K p ∈ d4Line K i }.ncard = 4 := by
  have hset : { i : Fin 16 | d4Point K p ∈ d4Line K i } =
      ↑(Finset.univ.filter fun i : Fin 16 ↦ d4LineLabel i p.1 = p.2) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact d4_incidence_iff K i p.1 p.2
  rw [hset, Set.ncard_coe_finset]
  exact (by decide : ∀ q : Fin 3 × (ZMod 2 × ZMod 2),
    (Finset.univ.filter fun i : Fin 16 ↦ d4LineLabel i q.1 = q.2).card = 4) p

/-- Bijective correspondence between `Fin 16` and zero-sum triples
`{ f : Fin 3 → ZMod 2 × ZMod 2 // f 0 + f 1 + f 2 = 0 }`. -/
noncomputable def d4LineLabelEquiv :
    Fin 16 ≃ { f : Fin 3 → ZMod 2 × ZMod 2 // f 0 + f 1 + f 2 = 0 } :=
  Equiv.ofBijective (fun i ↦ ⟨d4LineLabel i, d4LineLabel_sum_zero i⟩) (by
    have hinj : Function.Injective (fun i : Fin 16 ↦
        (⟨d4LineLabel i, d4LineLabel_sum_zero i⟩ :
          { f : Fin 3 → ZMod 2 × ZMod 2 // f 0 + f 1 + f 2 = 0 })) := by
      have hdec : ∀ i₁ i₂ : Fin 16, d4LineLabel i₁ = d4LineLabel i₂ → i₁ = i₂ := by decide
      intro i₁ i₂ h
      exact hdec i₁ i₂ (congrArg Subtype.val h)
    refine ⟨hinj, fun f ↦ ?_⟩
    have hsurj : ∀ (f0 f1 f2 : ZMod 2 × ZMod 2), f0 + f1 + f2 = 0 →
        ∃ i : Fin 16, d4LineLabel i 0 = f0 ∧ d4LineLabel i 1 = f1 ∧ d4LineLabel i 2 = f2 := by
      decide
    obtain ⟨i, h0, h1, h2⟩ := hsurj (f.1 0) (f.1 1) (f.1 2) f.2
    refine ⟨i, Subtype.ext (funext fun t ↦ ?_)⟩
    fin_cases t <;> assumption)

/-- Applying `d4LineLabelEquiv i` gives `d4LineLabel i`. -/
@[simp]
theorem d4LineLabelEquiv_apply (i : Fin 16) : (d4LineLabelEquiv i).1 = d4LineLabel i := by rfl

/-- The labeling `d4LineLabel` is injective on `Fin 16`. -/
theorem d4LineLabel_injective : Function.Injective d4LineLabel := fun _ _ h ↦
  d4LineLabelEquiv.injective (Subtype.ext h)

/-- Bijective correspondence between `d4LineSet K` and zero-sum triples matching the $3$
quadruple points on each line. -/
theorem d4_line_triple_bijection (K : Type*) [Field K] :
    ∃ e : d4LineSet K ≃ { f : Fin 3 → ZMod 2 × ZMod 2 // f 0 + f 1 + f 2 = 0 },
      ∀ (L : d4LineSet K),
        (d4PointSet K ∩ (L.1 : Set (ℙ K (Fin 4 → K)))) =
          Set.range (fun t : Fin 3 ↦ d4Point K (t, (e L).1 t)) := by
  let eL : Fin 16 ≃ d4LineSet K := Equiv.ofBijective (fun i ↦ ⟨d4Line K i, ⟨i, rfl⟩⟩)
    ⟨fun _ _ h ↦ d4Lines_injective K (congrArg Subtype.val h), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  refine ⟨eL.symm.trans d4LineLabelEquiv, fun L ↦ ?_⟩
  obtain ⟨i, hi⟩ := L.2
  have heL : eL.symm L = i := eL.symm_apply_eq.mpr (Subtype.ext hi.symm)
  have heq : (d4LineLabelEquiv i).1 = d4LineLabel i := by rfl
  ext Q
  simp only [Equiv.trans_apply, heL, Set.mem_inter_iff, Set.mem_range, d4PointSet_def]
  constructor
  · rintro ⟨⟨⟨t, g⟩, rfl⟩, hQL⟩
    have hgi : d4Point K (t, g) ∈ d4Line K i := hi ▸ hQL
    exact ⟨t, by rw [heq, (d4_incidence_iff K i t g).mp hgi]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨⟨(t, (d4LineLabelEquiv i).1 t), rfl⟩, ?_⟩
    rw [← hi, heq]
    exact (d4_incidence_iff K i t _).mpr rfl

end D4PointsAndIncidence

/-! ### Skewness, Two Common Skew Lines, and Connectedness -/

section D4SkewAndConnected

private lemma d4_det4_ne_zero_iff_disjoint_labels :
    ∀ i k : Fin 16,
      (det4Z (d4RowVec i 0) (d4RowVec i 1) (d4RowVec k 0) (d4RowVec k 1) ≠ 0 ↔
        ∀ t : Fin 3, d4LineLabel i t ≠ d4LineLabel k t) ∧
      (det4Z (d4RowVec i 0) (d4RowVec i 1) (d4RowVec k 0) (d4RowVec k 1) ≠ 0 →
        (det4Z (d4RowVec i 0) (d4RowVec i 1) (d4RowVec k 0) (d4RowVec k 1)).natAbs = 1) := by
  decide

/-- Two $D_4$ lines `d4Line K i` and `d4Line K k` are skew iff their $(\mathbb{Z}/2\mathbb{Z})^2$
label triples are disjoint in every coordinate `t : Fin 3`. -/
theorem d4_areSkew_iff (K : Type*) [Field K] (i k : Fin 16) :
    AreSkew (d4Line K i) (d4Line K k) ↔ ∀ t : Fin 3, d4LineLabel i t ≠ d4LineLabel k t := by
  rw [d4Line_def, d4Line_def, areSkew_span_iff_det4_ne_zero (d4ParamLine K i).line_submodule.symm
    (d4ParamLine K k).line_submodule.symm]
  have hcast : det4 (d4ParamLine K i).p₀ (d4ParamLine K i).p₁
      (d4ParamLine K k).p₀ (d4ParamLine K k).p₁ =
      ((det4 (d4RowVec i 0) (d4RowVec i 1) (d4RowVec k 0) (d4RowVec k 1) : ℤ) : K) := by
    change det4 (Int.castRingHom K ∘ d4RowVec i 0) (Int.castRingHom K ∘ d4RowVec i 1)
      (Int.castRingHom K ∘ d4RowVec k 0) (Int.castRingHom K ∘ d4RowVec k 1) =
      Int.castRingHom K (det4 (d4RowVec i 0) (d4RowVec i 1) (d4RowVec k 0) (d4RowVec k 1))
    exact (det4_map (Int.castRingHom K) _ _ _ _).symm
  rw [hcast, det4Z_eq]
  obtain ⟨hiff, habs⟩ := d4_det4_ne_zero_iff_disjoint_labels i k
  constructor
  · intro hne
    exact hiff.mp fun h0 ↦ hne (by rw [h0, Int.cast_zero])
  · intro hdisj
    exact intCast_ne_zero_of_natAbs_eq_one (habs (hiff.mpr hdisj))

private lemma d4_common_skew_labels_card :
    ∀ i k : Fin 16, i ≠ k →
      (Finset.univ.filter fun j : Fin 16 ↦ j ≠ i ∧ j ≠ k ∧
        (∀ t : Fin 3, d4LineLabel i t ≠ d4LineLabel j t) ∧
        (∀ t : Fin 3, d4LineLabel j t ≠ d4LineLabel k t)).card = 2 := by
  decide

/-- Every pair of distinct $D_4$ lines has exactly $2$ common skew $D_4$ lines. -/
theorem d4_common_skew_card (K : Type*) [Field K] {i k : Fin 16} (hik : i ≠ k) :
    { j : Fin 16 | j ≠ i ∧ j ≠ k ∧
      AreSkew (d4Line K i) (d4Line K j) ∧ AreSkew (d4Line K j) (d4Line K k) }.ncard = 2 := by
  have hset : { j : Fin 16 | j ≠ i ∧ j ≠ k ∧
      AreSkew (d4Line K i) (d4Line K j) ∧ AreSkew (d4Line K j) (d4Line K k) } =
      ↑(Finset.univ.filter fun j : Fin 16 ↦ j ≠ i ∧ j ≠ k ∧
        (∀ t : Fin 3, d4LineLabel i t ≠ d4LineLabel j t) ∧
        (∀ t : Fin 3, d4LineLabel j t ≠ d4LineLabel k t)) := by
    ext j
    simp [d4_areSkew_iff]
  rw [hset, Set.ncard_coe_finset]
  exact d4_common_skew_labels_card i k hik

private lemma d4_exists_common_skew (K : Type*) [Field K] {i k : Fin 16} (hik : i ≠ k) :
    ∃ j : Fin 16, AreSkew (d4Line K i) (d4Line K j) ∧ AreSkew (d4Line K j) (d4Line K k) := by
  have hc := d4_common_skew_card K hik
  obtain ⟨j, hj⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
    { j : Fin 16 | j ≠ i ∧ j ≠ k ∧
      AreSkew (d4Line K i) (d4Line K j) ∧ AreSkew (d4Line K j) (d4Line K k) }.ncard ≠ 0)
  exact ⟨j, hj.2.2⟩

/-- The distinct-line configuration groupoid on `d4LineSet K` is connected. -/
theorem d4_distinctGroupoid_connected (K : Type*) [Field K] :
    IsConnectedGroupoid ↥(lineConfigDistinctSubgroupoid (d4LineSet K)).objs := by
  rw [isConnectedGroupoid_iff]
  intro ⟨L₁, hL₁⟩ ⟨L₃, hL₃⟩
  rw [mem_lineConfigDistinctSubgroupoid_objs_iff] at hL₁ hL₃
  obtain ⟨i, rfl⟩ := hL₁
  obtain ⟨k, rfl⟩ := hL₃
  by_cases hik : i = k
  · subst hik; exact ⟨𝟙 _⟩
  · obtain ⟨j, hij, hjk⟩ := d4_exists_common_skew K hik
    exact ⟨⟨lineProjHom hij hjk, lineProjHom_mem_lineConfigDistinctSubgroupoid
      (d4Line_mem_d4LineSet K i) (d4Line_mem_d4LineSet K j) (d4Line_mem_d4LineSet K k)
      hij hjk ((d4Lines_injective K).ne hik)⟩⟩

/-- The configuration groupoid on `d4LineSet K` is connected. -/
theorem d4_groupoid_connected (K : Type*) [Field K] :
    IsConnectedGroupoid ↥(lineConfigSubgroupoid (d4LineSet K)).objs := by
  rw [isConnectedGroupoid_iff]
  intro ⟨L₁, hL₁⟩ ⟨L₃, hL₃⟩
  rw [mem_lineConfigSubgroupoid_objs_iff] at hL₁ hL₃
  have h1 : L₁ ∈ (lineConfigDistinctSubgroupoid (d4LineSet K)).objs :=
    (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr hL₁
  have h3 : L₃ ∈ (lineConfigDistinctSubgroupoid (d4LineSet K)).objs :=
    (mem_lineConfigDistinctSubgroupoid_objs_iff _ _).mpr hL₃
  obtain ⟨⟨γ, hγ⟩⟩ := (isConnectedGroupoid_iff.mp (d4_distinctGroupoid_connected K))
    ⟨L₁, h1⟩ ⟨L₃, h3⟩
  exact ⟨⟨γ, (Subgroupoid.le_iff _ _).mp (lineConfigDistinctSubgroupoid_le (d4LineSet K)) hγ⟩⟩

end D4SkewAndConnected

end Papers.arxiv_2511_05454
