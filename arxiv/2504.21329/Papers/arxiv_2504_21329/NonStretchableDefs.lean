module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21329.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Non-Stretchable Reeb Graph Drawing (Section 3, Lemma `lem:nonstretchable`)

This module proves Lemma `lem:nonstretchable` (`main.tex:490-496`): there exists a finite Reeb
graph `(G, h)` and an `xy`-monotone Reeb drawing `Γ` of `(G, h)` with `15` crossings such that
every straight-line Reeb drawing of `(G, h)` has at least `16` crossings.

## Main definitions

* `NSVert`: the finite vertex type of our 15-crossing non-stretchable Reeb graph.
* `nsReebGraph`: the Reeb graph `(G, h)` on `NSVert`.
* `nsCurvedDrawing`: the explicit piecewise-linear `xy`-monotone Reeb drawing `Γ` with `15`
  crossings.

## Main results

* `uncrossed_zigzag_strictMono_or_strictAnti`: general 2-level uncrossed zigzag locking lemma.
* `nsCurvedDrawing_isXYMonotone`: every edge of `Γ` is `xy`-monotone.
* `nsCurvedDrawing_crossingCount`: `Γ.crossingCount = 15`.
* `nsReebGraph_straightLine_crossingCount_ge`: every straight-line drawing of `nsReebGraph` has
  at least `16` crossings.
* `exists_nonstretchable_reebDrawing`: Lemma `lem:nonstretchable` (`main.tex:490-496`).
-/

open Set

namespace Papers.arxiv_2504_21329

public section

/-- **2-level uncrossed zigzag locking lemma**: if a drawing `D` of a Reeb graph `R` contains a
zigzag path `a 0 - u 0 - a 1 - u 1 - ... - u (m-1) - a m` where all `a i` share height `yA`, all
`u i` share height `yU ≠ yA`, and no two zigzag edges cross, then `D.xPos ∘ a` is either strictly
increasing or strictly decreasing. -/
theorem uncrossed_zigzag_strictMono_or_strictAnti {V : Type*} {R : ReebGraph V}
    (D : ReebDrawing R) {m : ℕ} (a : Fin (m + 1) → V) (u : Fin m → V)
    {yA yU : ℝ} (hy_ne : yA ≠ yU)
    (ha_h : ∀ i, R.height (a i) = yA) (hu_h : ∀ i, R.height (u i) = yU)
    (ha_inj : Function.Injective a) (hu_inj : Function.Injective u)
    (hL : ∀ i : Fin m, R.graph.Adj (a i.castSucc) (u i))
    (hR : ∀ i : Fin m, R.graph.Adj (u i) (a i.succ))
    (hnoL : ∀ (i j : Fin m), i ≠ j →
      ¬ D.EdgePairCrosses s(s(a i.castSucc, u i), s(a j.castSucc, u j)))
    (hnoR : ∀ (i j : Fin m), i ≠ j →
      ¬ D.EdgePairCrosses s(s(u i, a i.succ), s(u j, a j.succ))) :
    StrictMono (fun i ↦ D.xPos (a i)) ∨ StrictAnti (fun i ↦ D.xPos (a i)) := by
  have hstep : ∀ (x : V → ℝ) (y₁ y₂ : ℝ) (hy : y₁ < y₂)
      (p₁ q₁ p₂ q₂ : V) (h₁ : R.graph.Adj p₁ q₁) (h₂ : R.graph.Adj p₂ q₂)
      (hne : s(p₁, q₁) ≠ s(p₂, q₂))
      (hp₁ : R.height p₁ = y₁) (hq₁ : R.height q₁ = y₂)
      (hp₂ : R.height p₂ = y₁) (hq₂ : R.height q₂ = y₂)
      (hno : ¬ D.EdgePairCrosses s(s(p₁, q₁), s(p₂, q₂))),
      x = D.xPos → (D.xPos p₁ < D.xPos p₂ → D.xPos q₁ ≤ D.xPos q₂) := by
    intro _ y₁ y₂ hy p₁ q₁ p₂ q₂ h₁ h₂ hne hp₁ hq₁ hp₂ hq₂ hno _ hlt
    by_contra hgt
    push Not at hgt
    have hlo₁ : R.lo p₁ q₁ = y₁ := by rw [ReebGraph.lo_eq_min, hp₁, hq₁, min_eq_left hy.le]
    have hhi₁ : R.hi p₁ q₁ = y₂ := by rw [ReebGraph.hi_eq_max, hp₁, hq₁, max_eq_right hy.le]
    have hlo₂ : R.lo p₂ q₂ = y₁ := by rw [ReebGraph.lo_eq_min, hp₂, hq₂, min_eq_left hy.le]
    have hhi₂ : R.hi p₂ q₂ = y₂ := by rw [ReebGraph.hi_eq_max, hp₂, hq₂, max_eq_right hy.le]
    have hsub₁ : Icc y₁ y₂ ⊆ Icc (R.lo p₁ q₁) (R.hi p₁ q₁) := by rw [hlo₁, hhi₁]
    have hsub₂ : Icc y₁ y₂ ⊆ Icc (R.lo p₂ q₂) (R.hi p₂ q₂) := by rw [hlo₂, hhi₂]
    have h1l : D.xEdge h₁ y₁ = D.xPos p₁ := by rw [← hp₁, D.xEdge_left]
    have h2l : D.xEdge h₂ y₁ = D.xPos p₂ := by rw [← hp₂, D.xEdge_left]
    have h1r : D.xEdge h₁ y₂ = D.xPos q₁ := by rw [← hq₁, D.xEdge_right]
    have h2r : D.xEdge h₂ y₂ = D.xPos q₂ := by rw [← hq₂, D.xEdge_right]
    have hx₁ : D.xEdge h₁ y₁ < D.xEdge h₂ y₁ := by linarith
    have hx₂ : D.xEdge h₂ y₂ < D.xEdge h₁ y₂ := by linarith
    obtain ⟨y, _, hc⟩ := D.exists_cross_of_xEdge_lt_gt h₁ h₂ hne hy hsub₁ hsub₂ hx₁ hx₂
    exact hno (D.edgePairCrosses_of_crossesAt hc)
  -- Symmetry in height order: order transfer between `yA` and `yU` holds whether `yA < yU` or `yU <
  -- yA`.
  have hord : ∀ {p₁ q₁ p₂ q₂ : V} (h₁ : R.graph.Adj p₁ q₁) (h₂ : R.graph.Adj p₂ q₂),
      s(p₁, q₁) ≠ s(p₂, q₂) →
      R.height p₁ = yA → R.height q₁ = yU → R.height p₂ = yA → R.height q₂ = yU →
      ¬ D.EdgePairCrosses s(s(p₁, q₁), s(p₂, q₂)) →
      (D.xPos p₁ < D.xPos p₂ → D.xPos q₁ ≤ D.xPos q₂) ∧
      (D.xPos q₁ < D.xPos q₂ → D.xPos p₁ ≤ D.xPos p₂) := by
    intro p₁ q₁ p₂ q₂ h₁ h₂ hne hp₁ hq₁ hp₂ hq₂ hno
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt
    · refine ⟨hstep D.xPos yA yU hlt p₁ q₁ p₂ q₂ h₁ h₂ hne hp₁ hq₁ hp₂ hq₂ hno rfl, ?_⟩
      intro hq
      by_contra hp
      push Not at hp
      have hle := hstep D.xPos yA yU hlt p₂ q₂ p₁ q₁ h₂ h₁ hne.symm hp₂ hq₂ hp₁ hq₁
        (by rwa [Sym2.eq_swap]) rfl hp
      linarith
    · have hno' : ¬ D.EdgePairCrosses s(s(q₁, p₁), s(q₂, p₂)) := by
        simpa [Sym2.eq_swap] using hno
      have hne' : s(q₁, p₁) ≠ s(q₂, p₂) := by simpa [Sym2.eq_swap] using hne
      refine ⟨?_, hstep D.xPos yU yA hgt q₁ p₁ q₂ p₂ h₁.symm h₂.symm hne' hq₁ hp₁ hq₂ hp₂ hno' rfl⟩
      intro hp
      by_contra hq
      push Not at hq
      have hle := hstep D.xPos yU yA hgt q₂ p₂ q₁ p₁ h₂.symm h₁.symm hne'.symm hq₂ hp₂ hq₁ hp₁
        (by rwa [Sym2.eq_swap]) rfl hq
      linarith
  have ha_xne : ∀ {i j : Fin (m + 1)}, i ≠ j → D.xPos (a i) ≠ D.xPos (a j) :=
    fun hij ↦ D.xPos_ne_of_height_eq (ha_inj.ne hij) ((ha_h _).trans (ha_h _).symm)
  have hu_xne : ∀ {i j : Fin m}, i ≠ j → D.xPos (u i) ≠ D.xPos (u j) :=
    fun hij ↦ D.xPos_ne_of_height_eq (hu_inj.ne hij) ((hu_h _).trans (hu_h _).symm)
  have hne_sL : ∀ {i j : Fin m}, i ≠ j → s(a i.castSucc, u i) ≠ s(a j.castSucc, u j) := by
    intro i j hij h
    rcases Sym2.eq_iff.mp h with ⟨_, hu⟩ | ⟨hau, _⟩
    · exact hij (hu_inj hu)
    · exact hy_ne ((ha_h _).symm.trans ((congrArg R.height hau).trans (hu_h _)))
  have hne_sR : ∀ {i j : Fin m}, i ≠ j → s(u i, a i.succ) ≠ s(u j, a j.succ) := by
    intro i j hij h
    rcases Sym2.eq_iff.mp h with ⟨hu, _⟩ | ⟨hau, _⟩
    · exact hij (hu_inj hu)
    · exact hy_ne.symm ((hu_h _).symm.trans ((congrArg R.height hau).trans (ha_h _)))
  -- Prove that adjacent step signs match: `(x(a i) < x(a (i+1))) ↔ (x(a (i+1)) < x(a (i+2)))`.
  have hadj_mono : ∀ (k : ℕ) (hk : k + 2 ≤ m),
      D.xPos (a ⟨k, by omega⟩) < D.xPos (a ⟨k + 1, by omega⟩) →
      D.xPos (a ⟨k + 1, by omega⟩) < D.xPos (a ⟨k + 2, by omega⟩) := by
    intro k hk hlt
    let i : Fin m := ⟨k, by omega⟩
    let j : Fin m := ⟨k + 1, by omega⟩
    have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i, j] at this; omega
    -- Compare `(a i, u i)` with `(a j, u j)` = `(a (k+1), u (k+1))`.
    have hu_le : D.xPos (u i) ≤ D.xPos (u j) :=
      (hord (hL i) (hL j) (hne_sL hij) (ha_h _) (hu_h _) (ha_h _) (hu_h _) (hnoL i j hij)).1 hlt
    have hu_lt : D.xPos (u i) < D.xPos (u j) := lt_of_le_of_ne hu_le (hu_xne hij)
    -- Compare `(a (k+1), u i)` = `(u i, a i.succ)` with `(a (k+2), u j)` = `(u j, a j.succ)`.
    have hno' : ¬ D.EdgePairCrosses s(s(a i.succ, u i), s(a j.succ, u j)) := by
      simpa [Sym2.eq_swap] using hnoR i j hij
    have hne' : s(a i.succ, u i) ≠ s(a j.succ, u j) := by
      simpa [Sym2.eq_swap] using hne_sR hij
    have ha_le : D.xPos (a i.succ) ≤ D.xPos (a j.succ) :=
      (hord (hR i).symm (hR j).symm hne' (ha_h _) (hu_h _) (ha_h _) (hu_h _) hno').2 hu_lt
    have hne_fin : i.succ ≠ j.succ := by
      intro h; have := congrArg Fin.val h; dsimp [i, j] at this; omega
    exact lt_of_le_of_ne ha_le (ha_xne hne_fin)
  have hadj_anti : ∀ (k : ℕ) (hk : k + 2 ≤ m),
      D.xPos (a ⟨k + 1, by omega⟩) < D.xPos (a ⟨k, by omega⟩) →
      D.xPos (a ⟨k + 2, by omega⟩) < D.xPos (a ⟨k + 1, by omega⟩) := by
    intro k hk hgt
    let i : Fin m := ⟨k, by omega⟩
    let j : Fin m := ⟨k + 1, by omega⟩
    have hij : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [i, j] at this; omega
    have hu_le : D.xPos (u j) ≤ D.xPos (u i) :=
      (hord (hL j) (hL i) (hne_sL hij) (ha_h _) (hu_h _) (ha_h _) (hu_h _) (hnoL j i hij)).1 hgt
    have hu_lt : D.xPos (u j) < D.xPos (u i) := lt_of_le_of_ne hu_le (hu_xne hij)
    have hno' : ¬ D.EdgePairCrosses s(s(a j.succ, u j), s(a i.succ, u i)) := by
      simpa [Sym2.eq_swap] using hnoR j i hij
    have hne' : s(a j.succ, u j) ≠ s(a i.succ, u i) := by
      simpa [Sym2.eq_swap] using hne_sR hij
    have ha_le : D.xPos (a j.succ) ≤ D.xPos (a i.succ) :=
      (hord (hR j).symm (hR i).symm hne' (ha_h _) (hu_h _) (ha_h _) (hu_h _) hno').2 hu_lt
    exact lt_of_le_of_ne ha_le
      (ha_xne (by intro h; have := congrArg Fin.val h; dsimp [i, j] at this; omega))
  rcases eq_or_ne m 0 with rfl | hm0
  · left; intro i j hij; omega
  · have hne01 : (⟨0, by omega⟩ : Fin (m + 1)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    rcases lt_or_gt_of_ne (ha_xne hne01) with h01 | h10
    · left
      have hsucc : ∀ (k : ℕ) (hk : k + 1 ≤ m),
          D.xPos (a ⟨k, by omega⟩) < D.xPos (a ⟨k + 1, by omega⟩) := by
        intro k
        induction k with
        | zero => intro _; exact h01
        | succ k ih => intro hk; exact hadj_mono k hk (ih (by omega))
      exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ hsucc i.val (by omega)
    · right
      have hsucc : ∀ (k : ℕ) (hk : k + 1 ≤ m),
          D.xPos (a ⟨k + 1, by omega⟩) < D.xPos (a ⟨k, by omega⟩) := by
        intro k
        induction k with
        | zero => intro _; exact h10
        | succ k ih => intro hk; exact hadj_anti k hk (ih (by omega))
      exact Fin.strictAnti_iff_succ_lt.mpr fun i ↦ hsucc i.val (by omega)

/-- Vertex type of the 15-crossing non-stretchable Reeb graph (`main.tex:490-496`). -/
inductive NSVert : Type
  | a (i : Fin 5)
  | b (i : Fin 5)
  | botU (c : Fin 16) (i : Fin 4)
  | topU (c : Fin 16) (i : Fin 4)
  | pilL (c : Fin 16)
  | pilR (c : Fin 16)
  | w1
  | w2
  | w3
  | zL (j : Fin 3)
  | zR (j : Fin 3)
  deriving DecidableEq

private def nsVertToSum : NSVert →
    Fin 5 ⊕ Fin 5 ⊕ (Fin 16 × Fin 4) ⊕ (Fin 16 × Fin 4) ⊕ Fin 16 ⊕ Fin 16 ⊕
      Fin 3 ⊕ Fin 3 ⊕ Fin 3
  | .a i => Sum.inl i
  | .b i => Sum.inr (Sum.inl i)
  | .botU c i => Sum.inr (Sum.inr (Sum.inl (c, i)))
  | .topU c i => Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, i))))
  | .pilL c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c))))
  | .pilR c => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))))
  | .w1 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0))))))
  | .w2 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1))))))
  | .w3 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))))
  | .zL j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))))
  | .zR j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))))))

private theorem nsVertToSum_injective : Function.Injective nsVertToSum := by
  intro x y h
  cases x <;> cases y <;>
    simp only [nsVertToSum, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals first
    | rfl
    | exact congrArg _ h
    | exact congrArg₂ _ h.1 h.2
    | exact absurd h (by decide)

instance : Finite NSVert := Finite.of_injective nsVertToSum nsVertToSum_injective

/-- Height assignment `h : NSVert → ℝ` of the non-stretchable Reeb graph. -/
@[expose] noncomputable def nsHeight : NSVert → ℝ
  | .a _ => 0
  | .b _ => 2
  | .botU c _ => -((c.val : ℝ) + 1)
  | .topU c _ => 2 + ((c.val : ℝ) + 1)
  | .pilL _ => 1
  | .pilR _ => 1
  | .w1 => 1
  | .w2 => 1
  | .w3 => 1
  | .zL _ => 1 / 2
  | .zR _ => 1 / 2

/-- Directed (lower-to-upper) edge relation of the non-stretchable Reeb graph. -/
@[expose] def nsEdgeUp : NSVert → NSVert → Prop
  | .botU _ i, .a j => j = i.castSucc ∨ j = i.succ
  | .b j, .topU _ i => j = i.castSucc ∨ j = i.succ
  | .a 0, .pilL _ => True
  | .pilL _, .b 0 => True
  | .a 4, .pilR _ => True
  | .pilR _, .b 4 => True
  | .a i, .b j => (i = 1 ∨ i = 2 ∨ i = 3) ∧ (j = 1 ∨ j = 2 ∨ j = 3) ∧ i ≠ j
  | .w1, .b j => j = 1 ∨ j = 2
  | .w3, .b j => j = 2 ∨ j = 3
  | .a 1, .zL _ => True
  | .zL _, .w2 => True
  | .a 3, .zR _ => True
  | .zR _, .w2 => True
  | _, _ => False

/-- Every upward edge of `nsReebGraph` strictly increases height. -/
theorem nsEdgeUp_height_lt {u v : NSVert} (h : nsEdgeUp u v) :
    nsHeight u < nsHeight v := by
  cases u with
  | botU c _ =>
    cases v <;> simp only [nsEdgeUp] at h
    simp only [nsHeight]; linarith [Nat.cast_nonneg (α := ℝ) c.val]
  | b _ =>
    cases v with
    | topU c _ => simp only [nsHeight]; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | _ => simp only [nsEdgeUp] at h
  | _ =>
    cases v <;> simp only [nsEdgeUp] at h
    all_goals simp only [nsHeight]; norm_num

/-- Undirected adjacency relation of `nsReebGraph`. -/
@[expose] def nsAdj (u v : NSVert) : Prop := nsEdgeUp u v ∨ nsEdgeUp v u

/-- The 15-crossing non-stretchable Reeb graph `(G, h)` on `NSVert`. -/
@[expose] noncomputable def nsReebGraph : ReebGraph NSVert where
  graph :=
    { Adj := nsAdj
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with h | h <;> exact lt_irrefl _ (nsEdgeUp_height_lt h)⟩ }
  height := nsHeight
  height_ne_of_adj := fun _ _ h ↦ by
    rcases h with h | h
    · exact (nsEdgeUp_height_lt h).ne
    · exact (nsEdgeUp_height_lt h).ne'

/-- Explicit vertex `x`-coordinates for the 15-crossing curved `xy`-monotone drawing `Γ`. -/
@[expose] noncomputable def nsCurvedXPos : NSVert → ℝ
  | .a 0 => -10
  | .a 1 => 0
  | .a 2 => 1
  | .a 3 => 2
  | .a 4 => 20
  | .b 0 => -10
  | .b 1 => 10
  | .b 2 => 11
  | .b 3 => 12
  | .b 4 => 20
  | .botU _ 0 => -5
  | .botU _ 1 => 1 / 2
  | .botU _ 2 => 3 / 2
  | .botU _ 3 => 11
  | .topU _ 0 => 0
  | .topU _ 1 => 21 / 2
  | .topU _ 2 => 23 / 2
  | .topU _ 3 => 16
  | .pilL c => -20 - (c.val : ℝ)
  | .pilR c => 30 + (c.val : ℝ)
  | .w1 => 7 / 2
  | .w2 => 11 / 2
  | .w3 => 15 / 2
  | .zL j => 26 / 10 + (j.val : ℝ) / 10
  | .zR j => 36 / 10 + (j.val : ℝ) / 10

/-- Midpoint `x`-coordinate at `y = 1` for each of the 6 `C₆` edges `(a i, b j)`. -/
@[expose] def c6Mid : Fin 5 → Fin 5 → ℝ
  | 2, 1 => 3
  | 1, 2 => 4
  | 1, 3 => 5
  | 3, 1 => 6
  | 3, 2 => 7
  | 2, 3 => 8
  | _, _ => 0

/-- Piecewise-linear curve on `[0, 2]` with one bend at `(m, 1)` connecting `(x₀, 0)` to
`(x₂, 2)`. -/
@[expose] noncomputable def bentCurve (x₀ m x₂ y : ℝ) : ℝ :=
  if y ≤ 1 then linearInterp x₀ 0 m 1 y else linearInterp m 1 x₂ 2 y

/-- Evaluation of `bentCurve` on the lower half `y ≤ 1`. -/
theorem bentCurve_le_one (x₀ m x₂ y : ℝ) (hy : y ≤ 1) :
    bentCurve x₀ m x₂ y = x₀ + (m - x₀) * y := by
  simp only [bentCurve, hy, ↓reduceIte, linearInterp_eq]; ring

/-- Evaluation of `bentCurve` on the upper half `1 ≤ y`. -/
theorem bentCurve_ge_one (x₀ m x₂ y : ℝ) (hy : 1 ≤ y) :
    bentCurve x₀ m x₂ y = m + (x₂ - m) * (y - 1) := by
  rcases eq_or_lt_of_le hy with rfl | hgt
  · simp only [bentCurve, le_rfl, ↓reduceIte, linearInterp_eq]; ring
  · simp only [bentCurve, not_le.mpr hgt, ↓reduceIte, linearInterp_eq]; ring

private theorem continuous_bentCurve (x₀ m x₂ : ℝ) : Continuous (bentCurve x₀ m x₂) := by
  have h1 : Continuous (fun y ↦ linearInterp x₀ 0 m 1 y) := continuous_linearInterp _ _ _ _
  have h2 : Continuous (fun y ↦ linearInterp m 1 x₂ 2 y) := continuous_linearInterp _ _ _ _
  refine Continuous.if_le h1 h2 continuous_id continuous_const fun y hy ↦ ?_
  subst hy
  simp only [linearInterp_eq]
  ring

private theorem bentCurve_monotoneOn (x₀ m x₂ : ℝ) (h1 : x₀ ≤ m) (h2 : m ≤ x₂) :
    MonotoneOn (bentCurve x₀ m x₂) (Icc 0 2) := by
  intro y₁ hy₁ y₂ hy₂ hle
  by_cases h11 : y₁ ≤ 1 <;> by_cases h21 : y₂ ≤ 1
  · rw [bentCurve_le_one _ _ _ _ h11, bentCurve_le_one _ _ _ _ h21]
    nlinarith
  · rw [bentCurve_le_one _ _ _ _ h11, bentCurve_ge_one _ _ _ _ (le_of_not_ge h21)]
    nlinarith
  · linarith
  · rw [bentCurve_ge_one _ _ _ _ (le_of_not_ge h11), bentCurve_ge_one _ _ _ _ (le_of_not_ge h21)]
    nlinarith

/-- Raw directed curve function `nsCurveUp u v y` for an upward edge `nsEdgeUp u v`. -/
@[expose] noncomputable def nsCurveUp (u v : NSVert) (y : ℝ) : ℝ :=
  match u, v with
  | .a i, .b j => bentCurve (nsCurvedXPos (.a i)) (c6Mid i j) (nsCurvedXPos (.b j)) y
  | _, _ => linearInterp (nsCurvedXPos u) (nsHeight u) (nsCurvedXPos v) (nsHeight v) y

private theorem nsCurveUp_continuous (u v : NSVert) : Continuous (nsCurveUp u v) := by
  change Continuous (fun y ↦ nsCurveUp u v y)
  cases u <;> cases v <;> simp only [nsCurveUp]
  all_goals first | exact continuous_bentCurve _ _ _ | exact continuous_linearInterp _ _ _ _

private theorem nsCurveUp_left {u v : NSVert} (h : nsEdgeUp u v) :
    nsCurveUp u v (nsHeight u) = nsCurvedXPos u := by
  cases u <;> cases v
  all_goals simp only [nsEdgeUp] at h
  all_goals first
    | (simp only [nsCurveUp, nsHeight]; rw [bentCurve_le_one _ _ _ _ (by norm_num)]; ring)
    | (simp only [nsCurveUp]; exact linearInterp_left _ _ _ _)

private theorem nsCurveUp_right {u v : NSVert} (h : nsEdgeUp u v) :
    nsCurveUp u v (nsHeight v) = nsCurvedXPos v := by
  have hne : nsHeight u ≠ nsHeight v := (nsEdgeUp_height_lt h).ne
  cases u <;> cases v
  all_goals simp only [nsEdgeUp] at h
  all_goals first
    | (simp only [nsCurveUp, nsHeight]; rw [bentCurve_ge_one _ _ _ _ (by norm_num)]; ring)
    | (simp only [nsCurveUp]; exact linearInterp_right hne)

private theorem nsCurvedXPos_injective :
    Function.Injective (fun v : NSVert ↦ (nsCurvedXPos v, nsHeight v)) := by
  intro u v h
  have hx : nsCurvedXPos u = nsCurvedXPos v := congrArg Prod.fst h
  have hy : nsHeight u = nsHeight v := congrArg Prod.snd h
  cases u with
  | a i =>
    cases v with
    | a j =>
      fin_cases i <;> fin_cases j <;> simp [nsCurvedXPos] at hx ⊢ <;> norm_num at hx
    | botU c j => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | topU c j => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | _ => simp [nsHeight] at hy
  | b i =>
    cases v with
    | b j =>
      fin_cases i <;> fin_cases j <;> simp [nsCurvedXPos] at hx ⊢ <;> norm_num at hx
    | botU c j => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | topU c j => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | zL _ | zR _ => simp [nsHeight] at hy; norm_num at hy
    | _ => simp [nsHeight] at hy
  | botU c₁ i₁ =>
    cases v with
    | botU c₂ i₂ =>
      simp only [nsHeight] at hy
      have hc : c₁ = c₂ := Fin.ext (by exact_mod_cast (by linarith : (c₁.val : ℝ) = c₂.val))
      subst hc
      fin_cases i₁ <;> fin_cases i₂ <;> simp [nsCurvedXPos] at hx ⊢ <;> norm_num at hx
    | topU c₂ _ =>
      simp [nsHeight] at hy
      have h1 : 0 ≤ (c₁.val : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (c₂.val : ℝ) := Nat.cast_nonneg _
      linarith
    | _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c₁.val]
  | topU c₁ i₁ =>
    cases v with
    | topU c₂ i₂ =>
      simp only [nsHeight] at hy
      have hc : c₁ = c₂ := Fin.ext (by exact_mod_cast (by linarith : (c₁.val : ℝ) = c₂.val))
      subst hc
      fin_cases i₁ <;> fin_cases i₂ <;> simp [nsCurvedXPos] at hx ⊢ <;> norm_num at hx
    | botU c₂ _ =>
      simp [nsHeight] at hy
      have h1 : 0 ≤ (c₁.val : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (c₂.val : ℝ) := Nat.cast_nonneg _
      linarith
    | _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c₁.val]
  | pilL c₁ =>
    cases v with
    | pilL c₂ =>
      simp only [nsCurvedXPos] at hx
      exact congrArg NSVert.pilL (Fin.ext (by exact_mod_cast (by linarith : (c₁.val : ℝ) = c₂.val)))
    | pilR c₂ =>
      simp [nsCurvedXPos] at hx
      have h1 : 0 ≤ (c₁.val : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (c₂.val : ℝ) := Nat.cast_nonneg _
      linarith
    | w1 | w2 | w3 => simp [nsCurvedXPos] at hx; linarith [Nat.cast_nonneg (α := ℝ) c₁.val]
    | botU c₂ _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c₂.val]
    | topU c₂ _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c₂.val]
    | _ => simp [nsHeight] at hy
  | pilR c₁ =>
    cases v with
    | pilR c₂ =>
      simp only [nsCurvedXPos] at hx
      exact congrArg NSVert.pilR (Fin.ext (by exact_mod_cast (by linarith : (c₁.val : ℝ) = c₂.val)))
    | pilL c₂ =>
      simp [nsCurvedXPos] at hx
      have h1 : 0 ≤ (c₁.val : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ (c₂.val : ℝ) := Nat.cast_nonneg _
      linarith
    | w1 | w2 | w3 => simp [nsCurvedXPos] at hx; linarith [Nat.cast_nonneg (α := ℝ) c₁.val]
    | botU c₂ _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c₂.val]
    | topU c₂ _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c₂.val]
    | _ => simp [nsHeight] at hy
  | w1 =>
    cases v with
    | w1 => rfl
    | w2 | w3 => simp [nsCurvedXPos] at hx
    | pilL c => simp [nsCurvedXPos] at hx; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | pilR c => simp [nsCurvedXPos] at hx; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | botU c _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | topU c _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | _ => simp [nsHeight] at hy
  | w2 =>
    cases v with
    | w2 => rfl
    | w1 | w3 => simp [nsCurvedXPos] at hx
    | pilL c => simp [nsCurvedXPos] at hx; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | pilR c => simp [nsCurvedXPos] at hx; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | botU c _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | topU c _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | _ => simp [nsHeight] at hy
  | w3 =>
    cases v with
    | w3 => rfl
    | w1 | w2 => simp [nsCurvedXPos] at hx
    | pilL c => simp [nsCurvedXPos] at hx; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | pilR c => simp [nsCurvedXPos] at hx; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | botU c _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | topU c _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | _ => simp [nsHeight] at hy
  | zL j₁ =>
    cases v with
    | zL j₂ =>
      simp only [nsCurvedXPos] at hx
      exact congrArg NSVert.zL (Fin.ext (by exact_mod_cast (by linarith : (j₁.val : ℝ) = j₂.val)))
    | zR j₂ =>
      simp only [nsCurvedXPos] at hx
      have h1 : (j₁.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : j₁.val ≤ 2)
      have h2 : 0 ≤ (j₂.val : ℝ) := Nat.cast_nonneg _
      linarith
    | botU c _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | topU c _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | b _ => simp [nsHeight] at hy; norm_num at hy
    | _ => simp [nsHeight] at hy
  | zR j₁ =>
    cases v with
    | zR j₂ =>
      simp only [nsCurvedXPos] at hx
      exact congrArg NSVert.zR (Fin.ext (by exact_mod_cast (by linarith : (j₁.val : ℝ) = j₂.val)))
    | zL j₂ =>
      simp only [nsCurvedXPos] at hx
      have h1 : 0 ≤ (j₁.val : ℝ) := Nat.cast_nonneg _
      have h2 : (j₂.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : j₂.val ≤ 2)
      linarith
    | botU c _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | topU c _ => simp [nsHeight] at hy; linarith [Nat.cast_nonneg (α := ℝ) c.val]
    | b _ => simp [nsHeight] at hy; norm_num at hy
    | _ => simp [nsHeight] at hy

/-- Helper: on an edge of `L_bot`, `x(y)` lies strictly between `x(a j)` and `x(botU c i)`. -/
theorem botU_x_strict_between {c : Fin 16} {i : Fin 4} {j : Fin 5}
    (hj : j = i.castSucc ∨ j = i.succ) {y : ℝ}
    (hlo : -((c.val : ℝ) + 1) < y) (hhi : y < 0) :
    (j = i.castSucc →
      nsCurvedXPos (.a i.castSucc) < nsCurveUp (.botU c i) (.a j) y ∧
      nsCurveUp (.botU c i) (.a j) y < nsCurvedXPos (.botU c i)) ∧
    (j = i.succ →
      nsCurvedXPos (.botU c i) < nsCurveUp (.botU c i) (.a j) y ∧
      nsCurveUp (.botU c i) (.a j) y < nsCurvedXPos (.a i.succ)) := by
  have hden : 0 < ((c.val : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) c.val]
  have ht0 : 0 < (y - -((c.val : ℝ) + 1)) / (0 - -((c.val : ℝ) + 1)) :=
    div_pos (by linarith) (by linarith)
  have ht1 : (y - -((c.val : ℝ) + 1)) / (0 - -((c.val : ℝ) + 1)) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  constructor
  · rintro rfl
    simp only [nsCurveUp, nsHeight, linearInterp_eq]
    fin_cases i <;> dsimp [Fin.castSucc, Fin.succ] <;> simp only [nsCurvedXPos] <;>
      constructor <;> nlinarith
  · rintro rfl
    simp only [nsCurveUp, nsHeight, linearInterp_eq]
    fin_cases i <;> dsimp [Fin.castSucc, Fin.succ] <;> simp only [nsCurvedXPos] <;>
      constructor <;> nlinarith

/-- Helper: on an edge of `L_top`, `x(y)` lies strictly between `x(b j)` and `x(topU c i)`. -/
theorem topU_x_strict_between {c : Fin 16} {i : Fin 4} {j : Fin 5}
    (hj : j = i.castSucc ∨ j = i.succ) {y : ℝ}
    (hlo : 2 < y) (hhi : y < 2 + ((c.val : ℝ) + 1)) :
    (j = i.castSucc →
      nsCurvedXPos (.b i.castSucc) < nsCurveUp (.b j) (.topU c i) y ∧
      nsCurveUp (.b j) (.topU c i) y < nsCurvedXPos (.topU c i)) ∧
    (j = i.succ →
      nsCurvedXPos (.topU c i) < nsCurveUp (.b j) (.topU c i) y ∧
      nsCurveUp (.b j) (.topU c i) y < nsCurvedXPos (.b i.succ)) := by
  have hden : 0 < ((c.val : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) c.val]
  have ht0 : 0 < (y - 2) / (2 + ((c.val : ℝ) + 1) - 2) := div_pos (by linarith) (by linarith)
  have ht1 : (y - 2) / (2 + ((c.val : ℝ) + 1) - 2) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  constructor
  · rintro rfl
    simp only [nsCurveUp, nsHeight, linearInterp_eq]
    fin_cases i <;> dsimp [Fin.castSucc, Fin.succ] <;> simp only [nsCurvedXPos] <;>
      constructor <;> nlinarith
  · rintro rfl
    simp only [nsCurveUp, nsHeight, linearInterp_eq]
    fin_cases i <;> dsimp [Fin.castSucc, Fin.succ] <;> simp only [nsCurvedXPos] <;>
      constructor <;> nlinarith

private theorem nsCurveUp_ne_vertex {u v : NSVert} (h : nsEdgeUp u v) (w : NSVert)
    (hlo : nsHeight u < nsHeight w) (hhi : nsHeight w < nsHeight v) :
    nsCurveUp u v (nsHeight w) ≠ nsCurvedXPos w := by
  cases u with
  | botU c i =>
    cases v with
    | a j =>
      simp only [nsEdgeUp] at h
      simp only [nsHeight] at hlo hhi
      cases w with
      | botU c' i' =>
        simp only [nsHeight] at hlo hhi ⊢
        rcases h with rfl | rfl
        · have hb := (botU_x_strict_between (c := c) (i := i) (Or.inl rfl) hlo hhi).1 rfl
          fin_cases i <;> fin_cases i' <;> dsimp [Fin.castSucc, Fin.succ] at hb ⊢ <;>
            simp only [nsCurvedXPos] at hb ⊢ <;> linarith
        · have hb := (botU_x_strict_between (c := c) (i := i) (Or.inr rfl) hlo hhi).2 rfl
          fin_cases i <;> fin_cases i' <;> dsimp [Fin.castSucc, Fin.succ] at hb ⊢ <;>
            simp only [nsCurvedXPos] at hb ⊢ <;> linarith
      | topU c' _ => dsimp only at hhi; linarith [Nat.cast_nonneg (α := ℝ) c'.val]
      | _ => dsimp only at hhi; linarith
    | _ => simp [nsEdgeUp] at h
  | b j =>
    cases v with
    | topU c i =>
      simp only [nsEdgeUp] at h
      simp only [nsHeight] at hlo hhi
      cases w with
      | topU c' i' =>
        simp only [nsHeight] at hlo hhi ⊢
        rcases h with rfl | rfl
        · have hb := (topU_x_strict_between (c := c) (i := i) (Or.inl rfl) hlo hhi).1 rfl
          fin_cases i <;> fin_cases i' <;> dsimp [Fin.castSucc, Fin.succ] at hb ⊢ <;>
            simp only [nsCurvedXPos] at hb ⊢ <;> linarith
        · have hb := (topU_x_strict_between (c := c) (i := i) (Or.inr rfl) hlo hhi).2 rfl
          fin_cases i <;> fin_cases i' <;> dsimp [Fin.castSucc, Fin.succ] at hb ⊢ <;>
            simp only [nsCurvedXPos] at hb ⊢ <;> linarith
      | botU c' _ => dsimp only at hlo; linarith [Nat.cast_nonneg (α := ℝ) c'.val]
      | _ => dsimp only at hlo; linarith
    | _ => simp [nsEdgeUp] at h
  | a i =>
    cases v with
    | b j =>
      simp only [nsEdgeUp] at h
      simp only [nsHeight] at hlo hhi
      cases w with
      | pilL c =>
        simp only [nsHeight, nsCurveUp, nsCurvedXPos] at hlo hhi ⊢
        rw [bentCurve_le_one _ _ _ _ le_rfl]
        have hpos : 0 ≤ (c.val : ℝ) := Nat.cast_nonneg _
        rcases h with ⟨hi, hj, hij⟩
        fin_cases i <;> fin_cases j <;> simp at hi hj hij <;>
          simp [c6Mid] <;> linarith
      | pilR c =>
        simp only [nsHeight, nsCurveUp, nsCurvedXPos] at hlo hhi ⊢
        rw [bentCurve_le_one _ _ _ _ le_rfl]
        have hpos : 0 ≤ (c.val : ℝ) := Nat.cast_nonneg _
        rcases h with ⟨hi, hj, hij⟩
        fin_cases i <;> fin_cases j <;> simp at hi hj hij <;>
          simp [c6Mid] <;> linarith
      | w1 | w2 | w3 =>
        simp only [nsHeight, nsCurveUp] at hlo hhi ⊢
        rw [bentCurve_le_one _ _ _ _ le_rfl]
        rcases h with ⟨hi, hj, hij⟩
        fin_cases i <;> fin_cases j <;> simp at hi hj hij <;>
          simp [nsCurvedXPos, c6Mid] <;> norm_num
      | zL k =>
        simp only [nsHeight, nsCurveUp] at hlo hhi ⊢
        rw [bentCurve_le_one _ _ _ _ (by norm_num)]
        have hk0 : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
        have hk2 : (k.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : k.val ≤ 2)
        rcases h with ⟨hi, hj, hij⟩
        fin_cases i <;> fin_cases j <;> simp at hi hj hij <;>
          simp [nsCurvedXPos, c6Mid] <;> linarith
      | zR k =>
        simp only [nsHeight, nsCurveUp] at hlo hhi ⊢
        rw [bentCurve_le_one _ _ _ _ (by norm_num)]
        have hk0 : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
        have hk2 : (k.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : k.val ≤ 2)
        rcases h with ⟨hi, hj, hij⟩
        fin_cases i <;> fin_cases j <;> simp at hi hj hij <;>
          simp [nsCurvedXPos, c6Mid] <;> linarith
      | botU c _ => dsimp only at hlo; linarith [Nat.cast_nonneg (α := ℝ) c.val]
      | topU c _ => dsimp only at hhi; linarith [Nat.cast_nonneg (α := ℝ) c.val]
      | a _ | b _ => dsimp only at hlo hhi; linarith
    | pilL c =>
      simp only [nsEdgeUp] at h
      have hi0 : i = 0 := by fin_cases i <;> simp at h ⊢
      subst hi0
      simp only [nsHeight] at hlo hhi
      cases w with
      | zL k =>
        simp only [nsHeight, nsCurveUp, nsCurvedXPos, linearInterp_eq]
        have hc : 0 ≤ (c.val : ℝ) := Nat.cast_nonneg _
        have hk : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
        linarith
      | zR k =>
        simp only [nsHeight, nsCurveUp, nsCurvedXPos, linearInterp_eq]
        have hc : 0 ≤ (c.val : ℝ) := Nat.cast_nonneg _
        have hk : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
        linarith
      | botU c' _ => dsimp only at hlo; linarith [Nat.cast_nonneg (α := ℝ) c'.val]
      | topU c' _ => dsimp only at hhi; linarith [Nat.cast_nonneg (α := ℝ) c'.val]
      | _ => dsimp only at hlo hhi; linarith
    | pilR c =>
      simp only [nsEdgeUp] at h
      have hi4 : i = 4 := by fin_cases i <;> simp at h ⊢
      subst hi4
      simp only [nsHeight] at hlo hhi
      cases w with
      | zL k =>
        simp only [nsHeight, nsCurveUp, nsCurvedXPos, linearInterp_eq]
        have hc : 0 ≤ (c.val : ℝ) := Nat.cast_nonneg _
        have hk : (k.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : k.val ≤ 2)
        linarith
      | zR k =>
        simp only [nsHeight, nsCurveUp, nsCurvedXPos, linearInterp_eq]
        have hc : 0 ≤ (c.val : ℝ) := Nat.cast_nonneg _
        have hk : (k.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : k.val ≤ 2)
        linarith
      | botU c' _ => dsimp only at hlo; linarith [Nat.cast_nonneg (α := ℝ) c'.val]
      | topU c' _ => dsimp only at hhi; linarith [Nat.cast_nonneg (α := ℝ) c'.val]
      | _ => dsimp only at hlo hhi; linarith
    | zL _ | zR _ =>
      simp only [nsHeight] at hlo hhi
      cases w with
      | botU c' _ => dsimp only at hlo; linarith [Nat.cast_nonneg (α := ℝ) c'.val]
      | topU c' _ => dsimp only at hhi; linarith [Nat.cast_nonneg (α := ℝ) c'.val]
      | _ => dsimp only at hlo hhi; linarith
    | _ => simp [nsEdgeUp] at h
  | pilL _ | pilR _ | w1 | w3 | zL _ | zR _ =>
    cases v <;> simp only [nsEdgeUp] at h
    simp only [nsHeight] at hlo hhi
    cases w with
      | botU c' _ => dsimp only at hlo; linarith [Nat.cast_nonneg (α := ℝ) c'.val]
      | topU c' _ => dsimp only at hhi; linarith [Nat.cast_nonneg (α := ℝ) c'.val]
      | _ => dsimp only at hlo hhi; linarith
  | topU _ _ | w2 =>
    cases v <;> simp [nsEdgeUp] at h

/-- The explicit 15-crossing curved `xy`-monotone Reeb drawing `Γ` of `nsReebGraph`. -/
noncomputable def nsCurvedDrawing : ReebDrawing nsReebGraph where
  xPos := nsCurvedXPos
  pos_injective := nsCurvedXPos_injective
  xEdge u v _ :=
    if nsHeight u < nsHeight v then nsCurveUp u v else nsCurveUp v u
  xEdge_symm u v h y _ := by
    rcases lt_or_gt_of_ne (nsReebGraph.height_ne_of_adj h) with hlt | hgt
    · change nsHeight u < nsHeight v at hlt
      simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte]
    · change nsHeight v < nsHeight u at hgt
      simp only [hgt, not_lt.mpr hgt.le, ↓reduceIte]
  xEdge_continuousOn u v _ := by
    by_cases hlt : nsHeight u < nsHeight v
    · simp only [hlt, ↓reduceIte]; exact (nsCurveUp_continuous u v).continuousOn
    · simp only [hlt, ↓reduceIte]; exact (nsCurveUp_continuous v u).continuousOn
  xEdge_left u v h := by
    rcases h with h | h
    · have hlt := nsEdgeUp_height_lt h
      simp only [hlt, ↓reduceIte]
      exact nsCurveUp_left h
    · have hgt := nsEdgeUp_height_lt h
      simp only [not_lt.mpr hgt.le, ↓reduceIte]
      exact nsCurveUp_right h
  xEdge_right u v h := by
    rcases h with h | h
    · have hlt := nsEdgeUp_height_lt h
      simp only [hlt, ↓reduceIte]
      exact nsCurveUp_right h
    · have hgt := nsEdgeUp_height_lt h
      simp only [not_lt.mpr hgt.le, ↓reduceIte]
      exact nsCurveUp_left h
  xEdge_ne_vertex u v h w hlo hhi := by
    rcases h with h | h
    · have hlt := nsEdgeUp_height_lt h
      simp only [hlt, ↓reduceIte]
      have hlo' : nsHeight u < nsHeight w := by
        simpa [ReebGraph.lo_eq_min, nsReebGraph, min_eq_left hlt.le] using hlo
      have hhi' : nsHeight w < nsHeight v := by
        simpa [ReebGraph.hi_eq_max, nsReebGraph, max_eq_right hlt.le] using hhi
      exact nsCurveUp_ne_vertex h w hlo' hhi'
    · have hgt := nsEdgeUp_height_lt h
      simp only [not_lt.mpr hgt.le, ↓reduceIte]
      have hlo' : nsHeight v < nsHeight w := by
        simpa [ReebGraph.lo_eq_min, nsReebGraph, min_eq_right hgt.le] using hlo
      have hhi' : nsHeight w < nsHeight u := by
        simpa [ReebGraph.hi_eq_max, nsReebGraph, max_eq_left hgt.le] using hhi
      exact nsCurveUp_ne_vertex h w hlo' hhi'

/-- Evaluation of `nsCurvedDrawing.xEdge` on an upward edge. -/
theorem nsCurvedDrawing_xEdge_of_up {u v : NSVert} (h : nsEdgeUp u v) (y : ℝ) :
    nsCurvedDrawing.xEdge (Or.inl h) y = nsCurveUp u v y := by
  change (if nsHeight u < nsHeight v then nsCurveUp u v else nsCurveUp v u) y = _
  simp only [nsEdgeUp_height_lt h, ↓reduceIte]

/-- Every edge of `nsCurvedDrawing` is `xy`-monotone (`main.tex:493`). -/
theorem nsCurvedDrawing_isXYMonotone : nsCurvedDrawing.IsXYMonotone := by
  rw [ReebDrawing.isXYMonotone_iff]
  intro u v h
  have hup_mono : ∀ {a b : NSVert} (hab : nsEdgeUp a b),
      MonotoneOn (nsCurveUp a b) (Icc (nsHeight a) (nsHeight b)) ∨
      AntitoneOn (nsCurveUp a b) (Icc (nsHeight a) (nsHeight b)) := by
    intro a b hab
    change MonotoneOn (fun y ↦ nsCurveUp a b y) _ ∨ AntitoneOn (fun y ↦ nsCurveUp a b y) _
    cases a with
    | a i =>
      cases b with
      | b j =>
        left
        simp only [nsEdgeUp] at hab
        simp only [nsCurveUp, nsHeight]
        rcases hab with ⟨hi, hj, hij⟩
        have h1 : nsCurvedXPos (.a i) ≤ c6Mid i j := by
          rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
            first | exact absurd rfl hij | (dsimp only [nsCurvedXPos, c6Mid]; norm_num)
        have h2 : c6Mid i j ≤ nsCurvedXPos (.b j) := by
          rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
            first | exact absurd rfl hij | (dsimp only [nsCurvedXPos, c6Mid]; norm_num)
        exact bentCurve_monotoneOn _ _ _ h1 h2
      | _ =>
        simp only [nsCurveUp]
        exact linearInterp_monotoneOn_or_antitoneOn _ _ _ _ _
    | _ =>
      cases b <;>
      · simp only [nsCurveUp]
        exact linearInterp_monotoneOn_or_antitoneOn _ _ _ _ _
  rcases h with h | h
  · have hlt := nsEdgeUp_height_lt h
    have hlo : nsReebGraph.lo u v = nsHeight u := by
      simp [ReebGraph.lo_eq_min, nsReebGraph, min_eq_left hlt.le]
    have hhi : nsReebGraph.hi u v = nsHeight v := by
      simp [ReebGraph.hi_eq_max, nsReebGraph, max_eq_right hlt.le]
    rw [hlo, hhi]
    simpa [nsCurvedDrawing, hlt] using hup_mono h
  · have hgt := nsEdgeUp_height_lt h
    have hlo : nsReebGraph.lo u v = nsHeight v := by
      simp [ReebGraph.lo_eq_min, nsReebGraph, min_eq_right hgt.le]
    have hhi : nsReebGraph.hi u v = nsHeight u := by
      simp [ReebGraph.hi_eq_max, nsReebGraph, max_eq_left hgt.le]
    rw [hlo, hhi]
    simpa [nsCurvedDrawing, not_lt.mpr hgt.le] using hup_mono h

/-- Explicit list of the 15 crossing edge pairs in `nsCurvedDrawing`. -/
@[expose] def nsCrossingPairs : Finset (Sym2 (Sym2 NSVert)) :=
  { s(s(.a 1, .b 2), s(.a 2, .b 1)),
    s(s(.a 1, .b 3), s(.a 2, .b 1)),
    s(s(.a 2, .b 3), s(.a 3, .b 1)),
    s(s(.a 2, .b 3), s(.a 3, .b 2)),
    s(s(.a 1, .b 2), s(.a 3, .b 1)),
    s(s(.a 1, .b 3), s(.a 3, .b 1)),
    s(s(.a 1, .b 3), s(.a 3, .b 2)),
    s(s(.w1, .b 2), s(.a 3, .b 1)),
    s(s(.w3, .b 2), s(.a 1, .b 3)),
    s(s(.a 1, .zL 0), s(.a 2, .b 1)),
    s(s(.a 1, .zL 1), s(.a 2, .b 1)),
    s(s(.a 1, .zL 2), s(.a 2, .b 1)),
    s(s(.a 3, .zR 0), s(.a 2, .b 3)),
    s(s(.a 3, .zR 1), s(.a 2, .b 3)),
    s(s(.a 3, .zR 2), s(.a 2, .b 3)) }

/-- The explicit crossing-pair finset has cardinality `15`. -/
theorem nsCrossingPairs_card : nsCrossingPairs.card = 15 := by decide

/-- Constructor equations for `nsHeight`. -/
@[simp] theorem nsHeight_a (i : Fin 5) : nsHeight (.a i) = 0 := rfl
@[simp] theorem nsHeight_b (i : Fin 5) : nsHeight (.b i) = 2 := rfl
@[simp] theorem nsHeight_botU (c : Fin 16) (i : Fin 4) :
    nsHeight (.botU c i) = -((c.val : ℝ) + 1) := rfl
@[simp] theorem nsHeight_topU (c : Fin 16) (i : Fin 4) :
    nsHeight (.topU c i) = 2 + ((c.val : ℝ) + 1) := rfl
@[simp] theorem nsHeight_pilL (c : Fin 16) : nsHeight (.pilL c) = 1 := rfl
@[simp] theorem nsHeight_pilR (c : Fin 16) : nsHeight (.pilR c) = 1 := rfl
@[simp] theorem nsHeight_w1 : nsHeight .w1 = 1 := rfl
@[simp] theorem nsHeight_w2 : nsHeight .w2 = 1 := rfl
@[simp] theorem nsHeight_w3 : nsHeight .w3 = 1 := rfl
@[simp] theorem nsHeight_zL (j : Fin 3) : nsHeight (.zL j) = 1 / 2 := rfl
@[simp] theorem nsHeight_zR (j : Fin 3) : nsHeight (.zR j) = 1 / 2 := rfl

/-- Projection equations for `nsReebGraph` and `nsAdj`. -/
@[simp] theorem nsReebGraph_height (v : NSVert) : nsReebGraph.height v = nsHeight v := rfl
theorem nsReebGraph_adj_iff (u v : NSVert) :
    nsReebGraph.graph.Adj u v ↔ nsEdgeUp u v ∨ nsEdgeUp v u := Iff.rfl
theorem nsAdj_iff (u v : NSVert) : nsAdj u v ↔ nsEdgeUp u v ∨ nsEdgeUp v u := Iff.rfl

/-- Constructor equations for `nsCurvedXPos`. -/
@[simp] theorem nsCurvedXPos_a0 : nsCurvedXPos (.a 0) = -10 := rfl
@[simp] theorem nsCurvedXPos_a1 : nsCurvedXPos (.a 1) = 0 := rfl
@[simp] theorem nsCurvedXPos_a2 : nsCurvedXPos (.a 2) = 1 := rfl
@[simp] theorem nsCurvedXPos_a3 : nsCurvedXPos (.a 3) = 2 := rfl
@[simp] theorem nsCurvedXPos_a4 : nsCurvedXPos (.a 4) = 20 := rfl
@[simp] theorem nsCurvedXPos_b0 : nsCurvedXPos (.b 0) = -10 := rfl
@[simp] theorem nsCurvedXPos_b1 : nsCurvedXPos (.b 1) = 10 := rfl
@[simp] theorem nsCurvedXPos_b2 : nsCurvedXPos (.b 2) = 11 := rfl
@[simp] theorem nsCurvedXPos_b3 : nsCurvedXPos (.b 3) = 12 := rfl
@[simp] theorem nsCurvedXPos_b4 : nsCurvedXPos (.b 4) = 20 := rfl
@[simp] theorem nsCurvedXPos_botU0 (c : Fin 16) : nsCurvedXPos (.botU c 0) = -5 := rfl
@[simp] theorem nsCurvedXPos_botU1 (c : Fin 16) : nsCurvedXPos (.botU c 1) = 1 / 2 := rfl
@[simp] theorem nsCurvedXPos_botU2 (c : Fin 16) : nsCurvedXPos (.botU c 2) = 3 / 2 := rfl
@[simp] theorem nsCurvedXPos_botU3 (c : Fin 16) : nsCurvedXPos (.botU c 3) = 11 := rfl
@[simp] theorem nsCurvedXPos_topU0 (c : Fin 16) : nsCurvedXPos (.topU c 0) = 0 := rfl
@[simp] theorem nsCurvedXPos_topU1 (c : Fin 16) : nsCurvedXPos (.topU c 1) = 21 / 2 := rfl
@[simp] theorem nsCurvedXPos_topU2 (c : Fin 16) : nsCurvedXPos (.topU c 2) = 23 / 2 := rfl
@[simp] theorem nsCurvedXPos_topU3 (c : Fin 16) : nsCurvedXPos (.topU c 3) = 16 := rfl
@[simp] theorem nsCurvedXPos_pilL (c : Fin 16) :
    nsCurvedXPos (.pilL c) = -20 - (c.val : ℝ) := rfl
@[simp] theorem nsCurvedXPos_pilR (c : Fin 16) :
    nsCurvedXPos (.pilR c) = 30 + (c.val : ℝ) := rfl
@[simp] theorem nsCurvedXPos_w1 : nsCurvedXPos .w1 = 7 / 2 := rfl
@[simp] theorem nsCurvedXPos_w2 : nsCurvedXPos .w2 = 11 / 2 := rfl
@[simp] theorem nsCurvedXPos_w3 : nsCurvedXPos .w3 = 15 / 2 := rfl
@[simp] theorem nsCurvedXPos_zL (j : Fin 3) :
    nsCurvedXPos (.zL j) = 26 / 10 + (j.val : ℝ) / 10 := rfl
@[simp] theorem nsCurvedXPos_zR (j : Fin 3) :
    nsCurvedXPos (.zR j) = 36 / 10 + (j.val : ℝ) / 10 := rfl

/-- Constructor equations for `c6Mid`. -/
@[simp] theorem c6Mid_2_1 : c6Mid 2 1 = 3 := rfl
@[simp] theorem c6Mid_1_2 : c6Mid 1 2 = 4 := rfl
@[simp] theorem c6Mid_1_3 : c6Mid 1 3 = 5 := rfl
@[simp] theorem c6Mid_3_1 : c6Mid 3 1 = 6 := rfl
@[simp] theorem c6Mid_3_2 : c6Mid 3 2 = 7 := rfl
@[simp] theorem c6Mid_2_3 : c6Mid 2 3 = 8 := rfl

/-- Constructor equations for `nsCurveUp`. -/
@[simp] theorem nsCurveUp_a_b (i j : Fin 5) (y : ℝ) :
    nsCurveUp (.a i) (.b j) y =
      bentCurve (nsCurvedXPos (.a i)) (c6Mid i j) (nsCurvedXPos (.b j)) y := rfl
@[simp] theorem nsCurveUp_botU_a (c : Fin 16) (i : Fin 4) (j : Fin 5) (y : ℝ) :
    nsCurveUp (.botU c i) (.a j) y =
      linearInterp (nsCurvedXPos (.botU c i)) (-((c.val : ℝ) + 1)) (nsCurvedXPos (.a j)) 0 y :=
  rfl
@[simp] theorem nsCurveUp_b_topU (j : Fin 5) (c : Fin 16) (i : Fin 4) (y : ℝ) :
    nsCurveUp (.b j) (.topU c i) y =
      linearInterp (nsCurvedXPos (.b j)) 2 (nsCurvedXPos (.topU c i)) (2 + ((c.val : ℝ) + 1)) y :=
  rfl
@[simp] theorem nsCurveUp_a_pilL (i : Fin 5) (c : Fin 16) (y : ℝ) :
    nsCurveUp (.a i) (.pilL c) y =
      linearInterp (nsCurvedXPos (.a i)) 0 (-20 - (c.val : ℝ)) 1 y := rfl
@[simp] theorem nsCurveUp_pilL_b (c : Fin 16) (j : Fin 5) (y : ℝ) :
    nsCurveUp (.pilL c) (.b j) y =
      linearInterp (-20 - (c.val : ℝ)) 1 (nsCurvedXPos (.b j)) 2 y := rfl
@[simp] theorem nsCurveUp_a_pilR (i : Fin 5) (c : Fin 16) (y : ℝ) :
    nsCurveUp (.a i) (.pilR c) y =
      linearInterp (nsCurvedXPos (.a i)) 0 (30 + (c.val : ℝ)) 1 y := rfl
@[simp] theorem nsCurveUp_pilR_b (c : Fin 16) (j : Fin 5) (y : ℝ) :
    nsCurveUp (.pilR c) (.b j) y =
      linearInterp (30 + (c.val : ℝ)) 1 (nsCurvedXPos (.b j)) 2 y := rfl
@[simp] theorem nsCurveUp_w1_b (j : Fin 5) (y : ℝ) :
    nsCurveUp .w1 (.b j) y = linearInterp (7 / 2) 1 (nsCurvedXPos (.b j)) 2 y := rfl
@[simp] theorem nsCurveUp_w3_b (j : Fin 5) (y : ℝ) :
    nsCurveUp .w3 (.b j) y = linearInterp (15 / 2) 1 (nsCurvedXPos (.b j)) 2 y := rfl
@[simp] theorem nsCurveUp_a_zL (i : Fin 5) (k : Fin 3) (y : ℝ) :
    nsCurveUp (.a i) (.zL k) y =
      linearInterp (nsCurvedXPos (.a i)) 0 (26 / 10 + (k.val : ℝ) / 10) (1 / 2) y := rfl
@[simp] theorem nsCurveUp_zL_w2 (k : Fin 3) (y : ℝ) :
    nsCurveUp (.zL k) .w2 y =
      linearInterp (26 / 10 + (k.val : ℝ) / 10) (1 / 2) (11 / 2) 1 y := rfl
@[simp] theorem nsCurveUp_a_zR (i : Fin 5) (k : Fin 3) (y : ℝ) :
    nsCurveUp (.a i) (.zR k) y =
      linearInterp (nsCurvedXPos (.a i)) 0 (36 / 10 + (k.val : ℝ) / 10) (1 / 2) y := rfl
@[simp] theorem nsCurveUp_zR_w2 (k : Fin 3) (y : ℝ) :
    nsCurveUp (.zR k) .w2 y =
      linearInterp (36 / 10 + (k.val : ℝ) / 10) (1 / 2) (11 / 2) 1 y := rfl

/-- Characterization of directed edges `nsEdgeUp u v`. -/
theorem nsEdgeUp_iff (u v : NSVert) :
    nsEdgeUp u v ↔
      match u, v with
      | .botU _ i, .a j => j = i.castSucc ∨ j = i.succ
      | .b j, .topU _ i => j = i.castSucc ∨ j = i.succ
      | .a 0, .pilL _ => True
      | .pilL _, .b 0 => True
      | .a 4, .pilR _ => True
      | .pilR _, .b 4 => True
      | .a i, .b j => (i = 1 ∨ i = 2 ∨ i = 3) ∧ (j = 1 ∨ j = 2 ∨ j = 3) ∧ i ≠ j
      | .w1, .b j => j = 1 ∨ j = 2
      | .w3, .b j => j = 2 ∨ j = 3
      | .a 1, .zL _ => True
      | .zL _, .w2 => True
      | .a 3, .zR _ => True
      | .zR _, .w2 => True
      | _, _ => False := Iff.rfl

/-- Explicit membership characterization for `nsCrossingPairs`. -/
theorem mem_nsCrossingPairs_iff (p : Sym2 (Sym2 NSVert)) :
    p ∈ nsCrossingPairs ↔
      p = s(s(.a 1, .b 2), s(.a 2, .b 1)) ∨
      p = s(s(.a 1, .b 3), s(.a 2, .b 1)) ∨
      p = s(s(.a 2, .b 3), s(.a 3, .b 1)) ∨
      p = s(s(.a 2, .b 3), s(.a 3, .b 2)) ∨
      p = s(s(.a 1, .b 2), s(.a 3, .b 1)) ∨
      p = s(s(.a 1, .b 3), s(.a 3, .b 1)) ∨
      p = s(s(.a 1, .b 3), s(.a 3, .b 2)) ∨
      p = s(s(.w1, .b 2), s(.a 3, .b 1)) ∨
      p = s(s(.w3, .b 2), s(.a 1, .b 3)) ∨
      p = s(s(.a 1, .zL 0), s(.a 2, .b 1)) ∨
      p = s(s(.a 1, .zL 1), s(.a 2, .b 1)) ∨
      p = s(s(.a 1, .zL 2), s(.a 2, .b 1)) ∨
      p = s(s(.a 3, .zR 0), s(.a 2, .b 3)) ∨
      p = s(s(.a 3, .zR 1), s(.a 2, .b 3)) ∨
      p = s(s(.a 3, .zR 2), s(.a 2, .b 3)) := by
  simp only [nsCrossingPairs, Finset.mem_insert, Finset.mem_singleton]

end

end Papers.arxiv_2504_21329
