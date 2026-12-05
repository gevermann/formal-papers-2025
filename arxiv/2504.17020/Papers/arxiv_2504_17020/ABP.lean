module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasper Engelen, Guillermo A. Pérez, Shrisha
   Rao, "Analyzing Value Functions of States in Parametric Markov Chains", arXiv:2504.17020,
   https://arxiv.org/abs/2504.17020, DOI: https://doi.org/10.1007/978-3-031-75775-4_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Depth
public import Papers.arxiv_2504_17020.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Branching Programs and Ben-Or–Cleve Simulation

This module formalizes Algebraic Branching Programs (ABPs, `main.tex:421–422`) and
Theorem 8 (`thm:ben-or-cleve`, `main.tex:424–426`, Ben-Or & Cleve [SICOMP 1992, Theorem 1])
of `arXiv:2504.17020`, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `ABP m`: single-source single-sink layered algebraic branching programs over `ℚ[x₁, …, xₘ]`
  with linear edge labels (`deg(ℓ(e)) ≤ 1`), size `|V|`, width `max_t |V_t|`, recursive vertex
  evaluation `layerEval`, and path-sum semantics `eval` (`eval_eq_sum_paths`).
* `thm_ben_or_cleve` and `thm_ben_or_cleve_sign`: any polynomial arithmetic circuit `c` over
  `ℚ[x₁, …, xₘ]` (or over `SignConst` constants `{-1, 0, 1}`) is simulated by an ABP of width
  at most `4` (in fact `≤ 3`) and size `≤ 3 * 4 ^ c.depth + 2 = O(4 ^ depth(c))`. When `c` uses
  only `SignConst` constants, every ABP edge label has support size `≤ 1` and `maxCoeff ≤ 1`.
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Matrix Cslib.Circuits

/-! ### Algebraic Branching Programs (`main.tex:421–422`) -/

/-- A single-source single-sink algebraic branching program (ABP) over `ℚ[x₁, …, xₘ]`
(`main.tex:421–422`): `numLayers + 1` vertex layers `V_0, …, V_L` with `|V_0| = |V_L| = 1`,
and linear edge labels `ℓ(u, v) ∈ ℚ[x₁, …, xₘ]` (`deg(ℓ(u, v)) ≤ 1`) between consecutive
layers. -/
structure ABP (m : ℕ) where
  /-- Number of edge layers `L` (so there are `L + 1` vertex layers `V_0, …, V_L`). -/
  numLayers : ℕ
  /-- Number of vertices `|V_t|` in each layer `t ∈ Fin (L + 1)`. -/
  layerWidth : Fin (numLayers + 1) → ℕ
  /-- Single source vertex in layer `0`. -/
  source_width : layerWidth 0 = 1
  /-- Single sink vertex in layer `L`. -/
  sink_width : layerWidth (Fin.last numLayers) = 1
  /-- Edge label matrix between layer `t` and layer `t + 1`. -/
  weight : (t : Fin numLayers) → Fin (layerWidth t.castSucc) → Fin (layerWidth t.succ) →
    MvPolynomial (Fin m) ℚ
  /-- Every edge label has total degree at most `1`. -/
  weight_deg : ∀ (t : Fin numLayers) (u : Fin (layerWidth t.castSucc))
    (v : Fin (layerWidth t.succ)), (weight t u v).totalDegree ≤ 1

namespace ABP

variable {m : ℕ}

/-- Total number of vertices `|V| = ∑_{t=0}^L |V_t|` (`main.tex:421`). -/
@[expose] def size (A : ABP m) : ℕ :=
  ∑ t : Fin (A.numLayers + 1), A.layerWidth t

/-- Width of the ABP `max_{t=0}^L |V_t|` (`main.tex:421`). -/
@[expose] def width (A : ABP m) : ℕ :=
  Finset.univ.sup A.layerWidth

theorem layerWidth_le_width (A : ABP m) (t : Fin (A.numLayers + 1)) :
    A.layerWidth t ≤ A.width :=
  Finset.le_sup (f := A.layerWidth) (Finset.mem_univ t)

/-- Maximal support size `s = max_{e ∈ E} |supp(ℓ(e))|` (`main.tex:481`). -/
noncomputable def maxEdgeSupport (A : ABP m) : ℕ :=
  Finset.univ.sup fun t : Fin A.numLayers =>
    Finset.univ.sup fun u : Fin (A.layerWidth t.castSucc) =>
      Finset.univ.sup fun v : Fin (A.layerWidth t.succ) =>
        (A.weight t u v).support.card

theorem support_card_le_maxEdgeSupport (A : ABP m) (t : Fin A.numLayers)
    (u : Fin (A.layerWidth t.castSucc)) (v : Fin (A.layerWidth t.succ)) :
    (A.weight t u v).support.card ≤ A.maxEdgeSupport := by
  unfold maxEdgeSupport
  refine (Finset.le_sup (f := fun v' => (A.weight t u v').support.card)
    (Finset.mem_univ v)).trans ?_
  refine (Finset.le_sup (f := fun u' =>
    Finset.univ.sup fun v' => (A.weight t u' v').support.card) (Finset.mem_univ u)).trans ?_
  exact Finset.le_sup (f := fun t' : Fin A.numLayers =>
    Finset.univ.sup fun u' : Fin (A.layerWidth t'.castSucc) =>
      Finset.univ.sup fun v' : Fin (A.layerWidth t'.succ) =>
        (A.weight t' u' v').support.card) (Finset.mem_univ t)

/-- Maximal edge representation size `max_{e ∈ E} ‖ℓ(e)‖` (`main.tex:481`). -/
noncomputable def maxEdgeRepSize (A : ABP m) : ℕ :=
  Finset.univ.sup fun t : Fin A.numLayers =>
    Finset.univ.sup fun u : Fin (A.layerWidth t.castSucc) =>
      Finset.univ.sup fun v : Fin (A.layerWidth t.succ) =>
        polyRepSize (A.weight t u v)

theorem polyRepSize_le_maxEdgeRepSize (A : ABP m) (t : Fin A.numLayers)
    (u : Fin (A.layerWidth t.castSucc)) (v : Fin (A.layerWidth t.succ)) :
    polyRepSize (A.weight t u v) ≤ A.maxEdgeRepSize := by
  unfold maxEdgeRepSize
  refine (Finset.le_sup (f := fun v' => polyRepSize (A.weight t u v'))
    (Finset.mem_univ v)).trans ?_
  refine (Finset.le_sup (f := fun u' =>
    Finset.univ.sup fun v' => polyRepSize (A.weight t u' v')) (Finset.mem_univ u)).trans ?_
  exact Finset.le_sup (f := fun t' : Fin A.numLayers =>
    Finset.univ.sup fun u' : Fin (A.layerWidth t'.castSucc) =>
      Finset.univ.sup fun v' : Fin (A.layerWidth t'.succ) =>
        polyRepSize (A.weight t' u' v')) (Finset.mem_univ t)

/-- Maximal coefficient component `max_{e ∈ E} coeff(ℓ(e))`. -/
noncomputable def maxEdgeCoeff (A : ABP m) : ℕ :=
  Finset.univ.sup fun t : Fin A.numLayers =>
    Finset.univ.sup fun u : Fin (A.layerWidth t.castSucc) =>
      Finset.univ.sup fun v : Fin (A.layerWidth t.succ) =>
        maxCoeff (A.weight t u v)

/-- Polynomial `⟦u⟧` computed from vertex `u` in layer `t` to the unique sink
(`main.tex:422, 491–496`), defined by backward recursion on `A.numLayers - t.val`. -/
noncomputable def layerEval (A : ABP m) :
    (t : Fin (A.numLayers + 1)) → Fin (A.layerWidth t) → MvPolynomial (Fin m) ℚ :=
  fun t =>
    if h : t.val = A.numLayers then fun _ => 1
    else
      let t' : Fin A.numLayers := ⟨t.val, by omega⟩
      fun u => ∑ v : Fin (A.layerWidth t'.succ),
        A.weight t' u v * A.layerEval t'.succ v
termination_by t => A.numLayers - t.val
decreasing_by
  simp only [Fin.val_succ]
  omega

/-- At the sink layer `L`, `layerEval` evaluates to `1`. -/
theorem layerEval_last (A : ABP m) (u : Fin (A.layerWidth (Fin.last A.numLayers))) :
    A.layerEval (Fin.last A.numLayers) u = 1 := by
  rw [layerEval]
  simp

/-- Recursive layer equation (`eqn:chonev-rec`, `main.tex:494–496`):
`⟦u⟧ = ∑_{v ∈ V_{t+1}} ℓ(u, v) * ⟦v⟧`. -/
theorem layerEval_castSucc (A : ABP m) (t : Fin A.numLayers)
    (u : Fin (A.layerWidth t.castSucc)) :
    A.layerEval t.castSucc u =
      ∑ v : Fin (A.layerWidth t.succ), A.weight t u v * A.layerEval t.succ v := by
  rw [layerEval]
  have hne : t.castSucc.val ≠ A.numLayers := Nat.ne_of_lt t.isLt
  split_ifs with h
  · exact absurd h hne
  · rfl

/-- The unique source vertex in layer `0`. -/
@[expose] def source (A : ABP m) : Fin (A.layerWidth 0) :=
  ⟨0, by rw [A.source_width]; decide⟩

/-- The unique sink vertex in layer `L`. -/
@[expose] def sink (A : ABP m) : Fin (A.layerWidth (Fin.last A.numLayers)) :=
  ⟨0, by rw [A.sink_width]; decide⟩

/-- The polynomial `⟦A⟧` computed by the ABP (`main.tex:422`). -/
@[expose] noncomputable def eval (A : ABP m) : MvPolynomial (Fin m) ℚ :=
  A.layerEval 0 A.source

theorem eval_eq_layerEval (A : ABP m) : A.eval = A.layerEval 0 A.source := rfl

/-- Generic layered DP evaluation by structural recursion on the number of edge layers `L`. -/
private noncomputable def layeredEval :
    (L : ℕ) → (W : Fin (L + 1) → ℕ) →
    ((t : Fin L) → Fin (W t.castSucc) → Fin (W t.succ) → MvPolynomial (Fin m) ℚ) →
    Fin (W 0) → MvPolynomial (Fin m) ℚ
  | 0, _, _, _ => 1
  | L + 1, W, wt, u =>
      ∑ v : Fin (W (0 : Fin (L + 1)).succ),
        wt 0 u v * layeredEval L (fun t => W t.succ) (fun t => wt t.succ) v

private theorem layeredEval_eq_sum_paths :
    ∀ (L : ℕ) (W : Fin (L + 1) → ℕ)
      (wt : (t : Fin L) → Fin (W t.castSucc) → Fin (W t.succ) → MvPolynomial (Fin m) ℚ)
      (u : Fin (W 0)),
      layeredEval L W wt u =
        ∑ p ∈ Finset.univ.filter (fun p : (t : Fin (L + 1)) → Fin (W t) => p 0 = u),
          ∏ t : Fin L, wt t (p t.castSucc) (p t.succ) := by
  intro L
  induction L with
  | zero =>
    intro W wt u
    simp only [layeredEval]
    symm
    let p0 : (t : Fin 1) → Fin (W t) := fun t => by
      have ht : t = 0 := Subsingleton.elim t 0
      exact ht ▸ u
    have hp0 : p0 ∈ Finset.univ.filter (fun p : (t : Fin 1) → Fin (W t) => p 0 = u) := by
      simp [p0]
    rw [Finset.sum_eq_single p0]
    · simp
    · intro p hp hne
      exfalso; apply hne
      have hp0' : p 0 = u := (Finset.mem_filter.mp hp).2
      funext t
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht; simpa [p0] using hp0'
    · intro hnot; exact absurd hp0 hnot
  | succ L ih =>
    intro W wt u
    have hstep : layeredEval (L + 1) W wt u =
        ∑ v : Fin (W (0 : Fin (L + 1)).succ),
          ∑ p ∈ Finset.univ.filter (fun q : (t : Fin (L + 1)) → Fin (W t.succ) => q 0 = v),
            wt 0 u v * ∏ t : Fin L, wt t.succ (p t.castSucc) (p t.succ) := by
      rw [layeredEval]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [ih (fun t => W t.succ) (fun t => wt t.succ) v, Finset.mul_sum]
    rw [hstep, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ t => Fin.cases u x.2 t) ?_ ?_ ?_ ?_
    · intro _ _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl⟩
    · intro ⟨v₁, q₁⟩ h₁ ⟨v₂, q₂⟩ h₂ heq
      have hq₁ : q₁ 0 = v₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).2
      have hq₂ : q₂ 0 = v₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).2
      have htail : q₁ = q₂ := by
        funext j
        have h := congrFun heq j.succ
        simpa using h
      subst htail
      have hv : v₁ = v₂ := hq₁.symm.trans hq₂
      subst hv; rfl
    · intro p hp
      have hp0 : p 0 = u := (Finset.mem_filter.mp hp).2
      refine ⟨⟨p 1, fun j => p j.succ⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, rfl⟩
      · funext t
        induction t using Fin.cases with
        | zero => exact hp0.symm
        | succ j => rfl
    · intro ⟨v, q⟩ hmem
      have hq0 : q 0 = v := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
      rw [Fin.prod_univ_succ]
      congr 1
      · change wt 0 u v = wt 0 u (q 0)
        rw [hq0]

private theorem weight_congr (A : ABP m) {k₁ k₂ : Fin A.numLayers} (hk : k₁ = k₂)
    {a₁ : Fin (A.layerWidth k₁.castSucc)} {b₁ : Fin (A.layerWidth k₁.succ)}
    {a₂ : Fin (A.layerWidth k₂.castSucc)} {b₂ : Fin (A.layerWidth k₂.succ)}
    (ha : a₁.val = a₂.val) (hb : b₁.val = b₂.val) :
    A.weight k₁ a₁ b₁ = A.weight k₂ a₂ b₂ := by
  subst hk
  rw [Fin.ext ha, Fin.ext hb]

private theorem layeredEval_congr {L : ℕ}
    {W₁ W₂ : Fin (L + 1) → ℕ}
    {wt₁ : (t : Fin L) → Fin (W₁ t.castSucc) → Fin (W₁ t.succ) → MvPolynomial (Fin m) ℚ}
    {wt₂ : (t : Fin L) → Fin (W₂ t.castSucc) → Fin (W₂ t.succ) → MvPolynomial (Fin m) ℚ}
    {u₁ : Fin (W₁ 0)} {u₂ : Fin (W₂ 0)}
    (hW : W₁ = W₂)
    (hwt : ∀ (t : Fin L) (a₁ : Fin (W₁ t.castSucc)) (b₁ : Fin (W₁ t.succ))
      (a₂ : Fin (W₂ t.castSucc)) (b₂ : Fin (W₂ t.succ)),
      a₁.val = a₂.val → b₁.val = b₂.val → wt₁ t a₁ b₁ = wt₂ t a₂ b₂)
    (hu : u₁.val = u₂.val) :
    layeredEval L W₁ wt₁ u₁ = layeredEval L W₂ wt₂ u₂ := by
  subst hW
  have hu' : u₁ = u₂ := Fin.ext hu
  subst hu'
  have hwt' : wt₁ = wt₂ := by
    funext t a b; exact hwt t a b a b rfl rfl
  subst hwt'; rfl

private theorem layerEval_eq_layeredEval (A : ABP m) :
    ∀ (r : ℕ) (t : Fin (A.numLayers + 1)) (hr : t.val + r = A.numLayers)
      (u : Fin (A.layerWidth t)),
      A.layerEval t u =
        layeredEval r
          (fun k => A.layerWidth ⟨t.val + k.val, by omega⟩)
          (fun k a b => A.weight ⟨t.val + k.val, by omega⟩ a b)
          (⟨u.val, by simp⟩) := by
  intro r
  induction r with
  | zero =>
    intro t hr u
    have htl : t = Fin.last A.numLayers := Fin.ext (by simp [Fin.val_last]; omega)
    subst htl
    rw [A.layerEval_last]; rfl
  | succ r ih =>
    intro t hr u
    let t' : Fin A.numLayers := ⟨t.val, by omega⟩
    have ht_eq : t = t'.castSucc := Fin.ext rfl
    have h1 : A.layerEval t u =
        ∑ v : Fin (A.layerWidth t'.succ), A.weight t' u v * A.layerEval t'.succ v := by
      cases ht_eq; exact A.layerEval_castSucc t' u
    rw [h1]
    change ∑ v : Fin (A.layerWidth t'.succ), A.weight t' u v * A.layerEval t'.succ v =
      ∑ v : Fin (A.layerWidth ⟨t.val + 1, by omega⟩),
        A.weight ⟨t.val + 0, by omega⟩ ⟨u.val, _⟩ v *
          layeredEval r (fun k => A.layerWidth ⟨t.val + (k.val + 1), by omega⟩)
            (fun k a b => A.weight ⟨t.val + (k.val + 1), by omega⟩ a b) v
    have ht1 : (⟨t.val + 1, by omega⟩ : Fin (A.numLayers + 1)) = t'.succ := Fin.ext (by simp [t'])
    refine Finset.sum_bij (fun v _ => ⟨v.val, by rw [ht1]; exact v.isLt⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro v₁ _ v₂ _ h; exact Fin.ext (congrArg Fin.val h)
    · intro v _
      exact ⟨⟨v.val, by rw [← ht1]; exact v.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro v _
      refine congrArg₂ (· * ·) ?_ ?_
      · exact A.weight_congr (Fin.ext (by simp [t'])) rfl rfl
      · rw [ih t'.succ (by simp [t']; omega) v]
        refine layeredEval_congr (funext fun k => ?_) (fun k a₁ b₁ a₂ b₂ ha hb => ?_) rfl
        · congr 1; ext; simp [t']; omega
        · exact A.weight_congr (Fin.ext (by simp [t']; omega)) ha hb

/-- Path-sum characterization of `ABP.eval`: `A.eval` equals the sum over all source-to-sink
paths of the product of edge labels along the path (`main.tex:422`). -/
theorem eval_eq_sum_paths (A : ABP m) :
    A.eval = ∑ p : (t : Fin (A.numLayers + 1)) → Fin (A.layerWidth t),
      ∏ t : Fin A.numLayers, A.weight t (p t.castSucc) (p t.succ) := by
  have h0 := layerEval_eq_layeredEval A A.numLayers 0 (by simp) A.source
  have hcongr : layeredEval A.numLayers
      (fun k : Fin (A.numLayers + 1) =>
        A.layerWidth ⟨(0 : Fin (A.numLayers + 1)).val + k.val, by simp [Nat.lt_succ_iff.mp k.isLt]⟩)
      (fun k a b => A.weight ⟨(0 : Fin (A.numLayers + 1)).val + k.val, by simp⟩ a b)
      ⟨A.source.val, by simp⟩ =
      layeredEval A.numLayers A.layerWidth A.weight A.source := by
    refine layeredEval_congr (funext fun k => ?_) (fun k a₁ b₁ a₂ b₂ ha hb => ?_) rfl
    · congr 1; ext; simp
    · exact A.weight_congr (Fin.ext (by simp)) ha hb
  rw [eval, h0, hcongr, layeredEval_eq_sum_paths]
  have hfilt : Finset.univ.filter (fun p : (t : Fin (A.numLayers + 1)) →
      Fin (A.layerWidth t) => p 0 = A.source) = Finset.univ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    ext
    have h1 := (p 0).isLt
    have hsw := A.source_width
    have h2 : A.source.val = 0 := rfl
    omega
  rw [hfilt]

/-- Build a width-`≤ 3` single-source single-sink ABP from a list `Ms` of `3 × 3`
linear-entry matrices over `ℚ[x₁, …, xₘ]`, computing `(Ms.prod) 0 2` when `Ms` is nonempty. -/
@[expose] noncomputable def ofMatrix3List {m : ℕ}
    (Ms : List (Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin m) ℚ)))
    (hdeg : ∀ M ∈ Ms, ∀ i j : Fin 3, (M i j).totalDegree ≤ 1) : ABP m where
  numLayers := Ms.length
  layerWidth t := if t.val = 0 ∨ t.val = Ms.length then 1 else 3
  source_width := by simp
  sink_width := by simp
  weight t u v :=
    let M := Ms.get t
    let row : Fin 3 := if h : t.val = 0 then 0 else ⟨u.val, by
      have hu := u.isLt
      have ht : t.val ≠ Ms.length := Nat.ne_of_lt t.isLt
      simp only [Fin.val_castSucc, h, ht, or_self, ite_false] at hu
      exact hu⟩
    let col : Fin 3 := if h : t.val + 1 = Ms.length then 2 else ⟨v.val, by
      have hv := v.isLt
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, h,
        ite_false] at hv
      exact hv⟩
    M row col
  weight_deg t u v := hdeg (Ms.get t) (List.get_mem Ms t) _ _

theorem width_ofMatrix3List_le {m : ℕ}
    (Ms : List (Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin m) ℚ)))
    (hdeg : ∀ M ∈ Ms, ∀ i j : Fin 3, (M i j).totalDegree ≤ 1) :
    (ofMatrix3List Ms hdeg).width ≤ 3 := by
  unfold width
  refine Finset.sup_le fun t _ => ?_
  dsimp only [ofMatrix3List]
  split_ifs <;> decide

theorem size_ofMatrix3List_le {m : ℕ}
    (Ms : List (Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin m) ℚ)))
    (hdeg : ∀ M ∈ Ms, ∀ i j : Fin 3, (M i j).totalDegree ≤ 1) :
    (ofMatrix3List Ms hdeg).size ≤ 3 * Ms.length + 2 := by
  unfold size
  rw [Fin.sum_univ_succ]
  have h0 : (ofMatrix3List Ms hdeg).layerWidth 0 = 1 :=
    (ofMatrix3List Ms hdeg).source_width
  have hrest : ∑ t : Fin Ms.length, (ofMatrix3List Ms hdeg).layerWidth t.succ ≤
      ∑ _t : Fin Ms.length, 3 := by
    refine Finset.sum_le_sum fun t _ => ?_
    dsimp only [ofMatrix3List]
    split_ifs <;> decide
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hrest
  rw [h0]
  exact (Nat.add_le_add_left hrest 1).trans (by omega)

/-- The ABP `ofMatrix3List Ms` computes the `(0, 2)` entry of the matrix product `Ms.prod`. -/
theorem eval_ofMatrix3List {m : ℕ}
    (Ms : List (Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin m) ℚ)))
    (hne : 0 < Ms.length)
    (hdeg : ∀ M ∈ Ms, ∀ i j : Fin 3, (M i j).totalDegree ≤ 1) :
    (ofMatrix3List Ms hdeg).eval = Ms.prod 0 2 := by
  let A := ofMatrix3List Ms hdeg
  suffices hgen : ∀ (r : ℕ) (_hr1 : 1 ≤ r) (_hrle : r ≤ Ms.length)
      (t : Fin (Ms.length + 1)) (_hr : t.val + r = Ms.length) (u : Fin (A.layerWidth t)),
        let row : Fin 3 := if h : t.val = 0 then 0 else ⟨u.val, by
          have hu := u.isLt
          have ht : t.val ≠ Ms.length := by omega
          simp only [A, ofMatrix3List, h, ht, or_self, ite_false] at hu
          exact hu⟩
        A.layerEval t u = (Ms.drop t.val).prod row 2 by
    have h0 := hgen Ms.length hne le_rfl 0 (by simp) A.source
    dsimp only at h0
    simp only [Fin.val_zero, List.drop_zero] at h0
    exact h0
  intro r hr1 hrle
  induction r with
  | zero => omega
  | succ r ih =>
    intro t hr u
    let t' : Fin Ms.length := ⟨t.val, by omega⟩
    have ht_eq : t = t'.castSucc := Fin.ext rfl
    have hdrop : Ms.drop t.val = Ms.get t' :: Ms.drop (t.val + 1) :=
      List.drop_eq_getElem_cons (i := t.val) (l := Ms) (by omega)
    have hstep_eval : A.layerEval t u =
        ∑ v : Fin (A.layerWidth t'.succ), A.weight t' u v * A.layerEval t'.succ v := by
      cases ht_eq; exact A.layerEval_castSucc t' u
    by_cases hr0 : r = 0
    · subst hr0
      have hlast : t.val + 1 = Ms.length := by omega
      have hdrop_nil : Ms.drop (t.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop, hdrop_nil, List.prod_cons, List.prod_nil, mul_one, hstep_eval]
      have hw_succ : A.layerWidth t'.succ = 1 := by
        simp [A, ofMatrix3List, t', hlast]
      have hv_eq : ∀ v : Fin (A.layerWidth t'.succ), v = ⟨0, by omega⟩ := fun v => by
        ext; have := v.isLt; omega
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · have hsink : t'.succ = Fin.last Ms.length := Fin.ext (by simp [t', hlast])
        have hev_last : ∀ (s : Fin (A.numLayers + 1)), s = Fin.last A.numLayers →
            ∀ w : Fin (A.layerWidth s), A.layerEval s w = 1 := by
          intro s hs; subst hs; exact A.layerEval_last
        have hev1 : A.layerEval t'.succ ⟨0, by omega⟩ = 1 := hev_last t'.succ hsink _
        rw [hev1, mul_one]
        dsimp only [A, ofMatrix3List, t']
        simp only [hlast, dite_true, List.get_eq_getElem]
      · intro v _ hne'; exact absurd (hv_eq v) hne'
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hr1' : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have hnotlast : t.val + 1 ≠ Ms.length := by omega
      have hw_succ : A.layerWidth t'.succ = 3 := by
        simp [A, ofMatrix3List, t', hnotlast]
      rw [hdrop, List.prod_cons, hstep_eval]
      dsimp only
      rw [Matrix.mul_apply]
      refine Finset.sum_bij (fun v _ => ⟨v.val, by have := v.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ _ v₂ _ h; exact Fin.ext (congrArg (Fin.val (n := 3)) h)
      · intro j _
        exact ⟨⟨j.val, by rw [hw_succ]; exact j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro v _
        have hstep := ih hr1' (by omega) t'.succ (by simp [t']; omega) v
        dsimp only at hstep
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false] at hstep
        have hv_row : (⟨v.val, by
            have := v.isLt
            simp only [A, ofMatrix3List, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, false_or, t', hnotlast, ite_false] at this
            exact this⟩ : Fin 3) =
            ⟨v.val, by have := v.isLt; omega⟩ := Fin.ext rfl
        rw [hstep, hv_row]
        refine congrArg₂ (· * ·) ?_ rfl
        dsimp only [A, ofMatrix3List, t']
        simp only [hnotlast, dite_false, List.get_eq_getElem]

/-- Edge-property transport for `ofMatrix3List`: if every entry of every matrix in `Ms` satisfies
`P`, then every edge label of `ofMatrix3List Ms` satisfies `P`. -/
theorem weight_ofMatrix3List_prop {m : ℕ}
    (Ms : List (Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin m) ℚ)))
    (hdeg : ∀ M ∈ Ms, ∀ i j : Fin 3, (M i j).totalDegree ≤ 1)
    {P : MvPolynomial (Fin m) ℚ → Prop}
    (hP : ∀ M ∈ Ms, ∀ i j : Fin 3, P (M i j))
    (t : Fin (ofMatrix3List Ms hdeg).numLayers)
    (u : Fin ((ofMatrix3List Ms hdeg).layerWidth t.castSucc))
    (v : Fin ((ofMatrix3List Ms hdeg).layerWidth t.succ)) :
    P ((ofMatrix3List Ms hdeg).weight t u v) :=
  hP (Ms.get t) (List.get_mem Ms t) _ _

end ABP

/-! ### Ben-Or–Cleve Theorem (`thm:ben-or-cleve`, Theorem 8, `main.tex:424–426`) -/

/-- `3 × 3` elementary transvection matrix `I + v · E_{a, b}`. -/
private def elemMat {R : Type*} [CommRing R] (a b : Fin 3) (v : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => (if i = j then 1 else 0) + (if i = a ∧ j = b then v else 0)

private theorem elemMat_apply_off {R : Type*} [CommRing R] {a b : Fin 3} (hab : a ≠ b) (v : R) :
    elemMat a b v a b = v := by
  simp [elemMat, hab]

private theorem elemMat_add {R : Type*} [CommRing R] {a b : Fin 3} (hab : a ≠ b) (u v : R) :
    elemMat a b u * elemMat a b v = elemMat a b (u + v) := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | (ext i j; fin_cases i <;> fin_cases j <;>
        simp [elemMat, Matrix.mul_apply, Fin.sum_univ_three, add_comm])

private theorem elemMat_commutator {R : Type*} [CommRing R] {a b c : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (u v : R) :
    elemMat a c u * elemMat c b v * elemMat a c (-u) * elemMat c b (-v) = elemMat a b (u * v) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hbc
    | exact absurd rfl hac
    | (ext i j; fin_cases i <;> fin_cases j <;>
        simp [elemMat, Matrix.mul_apply, Fin.sum_univ_three])

/-- Given distinct `a, b : Fin 3`, return the unique third index `c : Fin 3`. -/
private def thirdIdx (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

private theorem thirdIdx_ne_left {a b : Fin 3} (hab : a ≠ b) : thirdIdx a b ≠ a := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private theorem thirdIdx_ne_right {a b : Fin 3} (hab : a ≠ b) : thirdIdx a b ≠ b := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

/-- Unfolded arithmetic formula tree over constants `α` and `m` variables. -/
private inductive ArithExpr (α : Type*) (m : ℕ) : Type _
  | const (c : α)
  | var (i : Fin m)
  | add (e₁ e₂ : ArithExpr α m)
  | mul (e₁ e₂ : ArithExpr α m)

private def ArithExpr.depth {α : Type*} {m : ℕ} : ArithExpr α m → ℕ
  | .const _ => 1
  | .var _ => 0
  | .add e₁ e₂ => max e₁.depth e₂.depth + 1
  | .mul e₁ e₂ => max e₁.depth e₂.depth + 1

private noncomputable def ArithExpr.eval {α : Type*} {m : ℕ} (toQ : α → ℚ) :
    ArithExpr α m → MvPolynomial (Fin m) ℚ
  | .const c => C (toQ c)
  | .var i => X i
  | .add e₁ e₂ => e₁.eval toQ + e₂.eval toQ
  | .mul e₁ e₂ => e₁.eval toQ * e₂.eval toQ

/-- Unfold every wire of a `Program (arithSignature α) m g` into an `ArithExpr` of matching
polynomial value and depth `≤ wireDepths w`. -/
private theorem exists_arithExpr_of_program {α : Type*} {m : ℕ} (toQ : α → ℚ) :
    ∀ {g : ℕ} (p : Program (arithSignature α) m g) (w : Wire m g),
      ∃ e : ArithExpr α m,
        e.eval toQ = p.trace (arithInterpretationWith α (C ∘ toQ)) X w ∧
        e.depth ≤ p.wireDepths w := by
  intro g p
  induction p with
  | empty =>
    intro w
    cases w with
    | input i => exact ⟨.var i, rfl, le_rfl⟩
    | gate j => exact j.elim0
  | @gate g p line ih =>
    intro w
    cases w with
    | input i => exact ⟨.var i, rfl, le_rfl⟩
    | gate j =>
      induction j using Fin.lastCases with
      | cast j' =>
        obtain ⟨e, he, hd⟩ := ih (.gate j')
        exact ⟨e, by simpa [Program.trace_gate_castSucc] using he, by simpa using hd⟩
      | last =>
        cases hop : line.op with
        | const c =>
          refine ⟨.const c, ?_, ?_⟩
          · change C (toQ c) =
              (p.gate line).eval (arithInterpretationWith α (C ∘ toQ)) X (Fin.last g)
            rw [Program.eval_gate_last]
            cases line with
            | mk op' wires' => dsimp only at hop; subst hop; rfl
          · simp only [ArithExpr.depth, Program.wireDepths_gateWire, Program.depths_gate_last,
              Line.depth]
            omega
        | add =>
          let w₁ := line.wires (hop ▸ (0 : Fin 2))
          let w₂ := line.wires (hop ▸ (1 : Fin 2))
          obtain ⟨e₁, he₁, hd₁⟩ := ih w₁
          obtain ⟨e₂, he₂, hd₂⟩ := ih w₂
          refine ⟨.add e₁ e₂, ?_, ?_⟩
          · change e₁.eval toQ + e₂.eval toQ =
              (p.gate line).eval (arithInterpretationWith α (C ∘ toQ)) X (Fin.last g)
            rw [Program.eval_gate_last, he₁, he₂]
            cases line with
            | mk op' wires' => dsimp only at hop w₁ w₂; subst hop; rfl
          · simp only [ArithExpr.depth, Program.wireDepths_gateWire, Program.depths_gate_last]
            have hle_all := (Line.depth_le_add_one_iff (d := line.depth p.wireDepths - 1)
              line p.wireDepths).mp (by simp [Line.depth])
            have h1 := hle_all (hop ▸ (0 : Fin 2))
            have h2 := hle_all (hop ▸ (1 : Fin 2))
            have hpos : 1 ≤ line.depth p.wireDepths := by simp [Line.depth]
            dsimp only [w₁, w₂] at hd₁ hd₂
            omega
        | mul =>
          let w₁ := line.wires (hop ▸ (0 : Fin 2))
          let w₂ := line.wires (hop ▸ (1 : Fin 2))
          obtain ⟨e₁, he₁, hd₁⟩ := ih w₁
          obtain ⟨e₂, he₂, hd₂⟩ := ih w₂
          refine ⟨.mul e₁ e₂, ?_, ?_⟩
          · change e₁.eval toQ * e₂.eval toQ =
              (p.gate line).eval (arithInterpretationWith α (C ∘ toQ)) X (Fin.last g)
            rw [Program.eval_gate_last, he₁, he₂]
            cases line with
            | mk op' wires' => dsimp only at hop w₁ w₂; subst hop; rfl
          · simp only [ArithExpr.depth, Program.wireDepths_gateWire, Program.depths_gate_last]
            have hle_all := (Line.depth_le_add_one_iff (d := line.depth p.wireDepths - 1)
              line p.wireDepths).mp (by simp [Line.depth])
            have h1 := hle_all (hop ▸ (0 : Fin 2))
            have h2 := hle_all (hop ▸ (1 : Fin 2))
            have hpos : 1 ≤ line.depth p.wireDepths := by simp [Line.depth]
            dsimp only [w₁, w₂] at hd₁ hd₂
            omega

/-- Ben-Or–Cleve recursive `3 × 3` matrix factorization of an `ArithExpr` with sign `s ∈ {-1, 1}`:
produces a nonempty list of `≤ 4 ^ e.depth` elementary matrices whose product is
`elemMat a b (C s * e.eval toQ)`. -/
private noncomputable def benOrCleveMats {α : Type*} {m : ℕ} (toQ : α → ℚ)
    (a b : Fin 3) (s : ℤ) : ArithExpr α m → List (Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin m) ℚ))
  | .const c => [elemMat a b (C (s * toQ c))]
  | .var i => [elemMat a b (C (s : ℚ) * X i)]
  | .add e₁ e₂ => benOrCleveMats toQ a b s e₁ ++ benOrCleveMats toQ a b s e₂
  | .mul e₁ e₂ =>
      let c := thirdIdx a b
      benOrCleveMats toQ a c s e₁ ++ benOrCleveMats toQ c b 1 e₂ ++
        benOrCleveMats toQ a c (-s) e₁ ++ benOrCleveMats toQ c b (-1) e₂

private theorem benOrCleveMats_pos {α : Type*} {m : ℕ} (toQ : α → ℚ)
    (a b : Fin 3) (s : ℤ) (e : ArithExpr α m) :
    0 < (benOrCleveMats toQ a b s e).length := by
  induction e generalizing a b s with
  | const _ => simp [benOrCleveMats]
  | var _ => simp [benOrCleveMats]
  | add e₁ e₂ ih₁ _ =>
    simp only [benOrCleveMats, List.length_append]
    have := ih₁ a b s; omega
  | mul e₁ e₂ ih₁ _ =>
    simp only [benOrCleveMats, List.length_append]
    have := ih₁ a (thirdIdx a b) s; omega

private theorem benOrCleveMats_length_le {α : Type*} {m : ℕ} (toQ : α → ℚ)
    (a b : Fin 3) (s : ℤ) (e : ArithExpr α m) :
    (benOrCleveMats toQ a b s e).length ≤ 4 ^ e.depth := by
  induction e generalizing a b s with
  | const _ => simp [benOrCleveMats, ArithExpr.depth]
  | var _ => simp [benOrCleveMats, ArithExpr.depth]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [benOrCleveMats, List.length_append, ArithExpr.depth]
    have h1 := (ih₁ a b s).trans (Nat.pow_le_pow_right (by decide) (le_max_left e₁.depth e₂.depth))
    have h2 := (ih₂ a b s).trans (Nat.pow_le_pow_right (by decide) (le_max_right e₁.depth e₂.depth))
    rw [pow_succ]; omega
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [benOrCleveMats, List.length_append, ArithExpr.depth]
    have h1 := (ih₁ a (thirdIdx a b) s).trans
      (Nat.pow_le_pow_right (by decide) (le_max_left e₁.depth e₂.depth))
    have h2 := (ih₂ (thirdIdx a b) b 1).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right e₁.depth e₂.depth))
    have h3 := (ih₁ a (thirdIdx a b) (-s)).trans
      (Nat.pow_le_pow_right (by decide) (le_max_left e₁.depth e₂.depth))
    have h4 := (ih₂ (thirdIdx a b) b (-1)).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right e₁.depth e₂.depth))
    rw [pow_succ]; omega

private theorem benOrCleveMats_prod {α : Type*} {m : ℕ} (toQ : α → ℚ)
    (a b : Fin 3) (hab : a ≠ b) (s : ℤ) (e : ArithExpr α m) :
    (benOrCleveMats toQ a b s e).prod = elemMat a b (C (s : ℚ) * e.eval toQ) := by
  induction e generalizing a b s with
  | const c =>
    simp [benOrCleveMats, ArithExpr.eval, map_mul]
  | var i =>
    simp [benOrCleveMats, ArithExpr.eval]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [benOrCleveMats, List.prod_append, ih₁ a b hab s, ih₂ a b hab s,
      elemMat_add hab, ArithExpr.eval, mul_add]
  | mul e₁ e₂ ih₁ ih₂ =>
    have hac : a ≠ thirdIdx a b := (thirdIdx_ne_left hab).symm
    have hcb : thirdIdx a b ≠ b := thirdIdx_ne_right hab
    have hbc : b ≠ thirdIdx a b := hcb.symm
    simp only [benOrCleveMats, List.prod_append, ArithExpr.eval]
    rw [ih₁ a (thirdIdx a b) hac s, ih₂ (thirdIdx a b) b hcb 1,
      ih₁ a (thirdIdx a b) hac (-s), ih₂ (thirdIdx a b) b hcb (-1)]
    have h1 : C ((1 : ℤ) : ℚ) * e₂.eval toQ = e₂.eval toQ := by simp
    have h2 : C ((-s : ℤ) : ℚ) * e₁.eval toQ = -(C (s : ℚ) * e₁.eval toQ) := by simp
    have h3 : C ((-1 : ℤ) : ℚ) * e₂.eval toQ = -(e₂.eval toQ) := by simp
    rw [h1, h2, h3, elemMat_commutator hab hbc hac, mul_assoc]

private theorem elemMat_entries {R : Type*} [CommRing R] {P : R → Prop}
    (h0 : P 0) (h1 : P 1) {a b : Fin 3} (hab : a ≠ b) {v : R} (hv : P v)
    (i j : Fin 3) : P (elemMat a b v i j) := by
  dsimp only [elemMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ (i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
    simpa [hnot] using h1
  · by_cases hab' : i = a ∧ j = b
    · obtain ⟨hi, hj⟩ := hab'
      subst hi; subst hj
      simpa [hij] using hv
    · simpa [hij, hab'] using h0

private theorem benOrCleveMats_entries {α : Type*} {m : ℕ} (toQ : α → ℚ)
    {P : MvPolynomial (Fin m) ℚ → Prop}
    (h0 : P 0) (h1 : P 1)
    (hC : ∀ (c : α) (s : ℤ), s = 1 ∨ s = -1 → P (C (s * toQ c)))
    (hX : ∀ (i : Fin m) (s : ℤ), s = 1 ∨ s = -1 → P (C (s : ℚ) * X i))
    (a b : Fin 3) (hab : a ≠ b) (s : ℤ) (hs : s = 1 ∨ s = -1) (e : ArithExpr α m) :
    ∀ M ∈ benOrCleveMats toQ a b s e, ∀ i j : Fin 3, P (M i j) := by
  induction e generalizing a b s with
  | const c =>
    intro M hM i j
    simp only [benOrCleveMats, List.mem_singleton] at hM
    subst hM
    exact elemMat_entries h0 h1 hab (hC c s hs) i j
  | var k =>
    intro M hM i j
    simp only [benOrCleveMats, List.mem_singleton] at hM
    subst hM
    exact elemMat_entries h0 h1 hab (hX k s hs) i j
  | add e₁ e₂ ih₁ ih₂ =>
    intro M hM i j
    simp only [benOrCleveMats, List.mem_append] at hM
    rcases hM with hM | hM
    · exact ih₁ a b hab s hs M hM i j
    · exact ih₂ a b hab s hs M hM i j
  | mul e₁ e₂ ih₁ ih₂ =>
    intro M hM i j
    let c := thirdIdx a b
    have hac : a ≠ c := (thirdIdx_ne_left hab).symm
    have hcb : c ≠ b := thirdIdx_ne_right hab
    have hns : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
    simp only [benOrCleveMats, List.mem_append] at hM
    rcases hM with ((hM | hM) | hM) | hM
    · exact ih₁ a c hac s hs M hM i j
    · exact ih₂ c b hcb 1 (Or.inl rfl) M hM i j
    · exact ih₁ a c hac (-s) hns M hM i j
    · exact ih₂ c b hcb (-1) (Or.inr rfl) M hM i j

/-- **Theorem 8 (`thm:ben-or-cleve`, `main.tex:424–426`, Ben-Or & Cleve [SICOMP 1992, Theorem 1])**:
For any polynomial arithmetic circuit `c` over `ℚ[x₁, …, xₘ]`, there exists an algebraic branching
program `A` of width at most `4` (in fact `≤ 3`) and size at most `3 * 4 ^ c.depth + 2` computing
the same polynomial `A.eval = c.polynomial 0`. -/
theorem thm_ben_or_cleve {m : ℕ} (c : Circuit (arithSignature ℚ) m 1) :
    ∃ A : ABP m,
      A.eval = c.polynomial 0 ∧
      A.width ≤ 4 ∧
      A.size ≤ 3 * 4 ^ c.depth + 2 := by
  obtain ⟨e, heval, hdep⟩ := exists_arithExpr_of_program (id : ℚ → ℚ) c.program (c.outputs 0)
  have hcdep : c.program.wireDepths (c.outputs 0) ≤ c.depth :=
    (Circuit.depth_le_iff c).mp le_rfl 0
  have hed : e.depth ≤ c.depth := hdep.trans hcdep
  let Ms := benOrCleveMats (id : ℚ → ℚ) 0 2 1 e
  have hne : 0 < Ms.length := benOrCleveMats_pos id 0 2 1 e
  have hdeg : ∀ M ∈ Ms, ∀ i j : Fin 3, (M i j).totalDegree ≤ 1 :=
    benOrCleveMats_entries (P := fun p => p.totalDegree ≤ 1) id (by simp) (by simp)
      (fun q s _ => by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1)
      (fun k s _ => by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])
      0 2 (by decide) 1 (Or.inl rfl) e
  let A := ABP.ofMatrix3List Ms hdeg
  refine ⟨A, ?_, (ABP.width_ofMatrix3List_le Ms hdeg).trans (by decide), ?_⟩
  · rw [ABP.eval_ofMatrix3List Ms hne hdeg, benOrCleveMats_prod id 0 2 (by decide) 1 e,
      elemMat_apply_off (by decide)]
    simpa [Circuit.polynomial, Circuit.eval] using heval
  · have hlen : Ms.length ≤ 4 ^ c.depth :=
      (benOrCleveMats_length_le id 0 2 1 e).trans (Nat.pow_le_pow_right (by decide) hed)
    have hsz := ABP.size_ofMatrix3List_le Ms hdeg
    dsimp only [A]; omega

/-- Signed-constant specialization of **Theorem 8 (`thm:ben-or-cleve`)**: for any circuit `c` over
`SignConst = {-1, 0, 1}`, the Ben-Or–Cleve ABP `A` has width `≤ 4`, size `≤ 3 * 4 ^ c.depth + 2`,
and every edge label in `{0, ±1, ±x_k}` (hence `maxEdgeSupport ≤ 1`, `maxEdgeCoeff ≤ 1`, and
`maxEdgeRepSize ≤ 4`). -/
theorem thm_ben_or_cleve_sign {m : ℕ} (c : Circuit (arithSignature SignConst) m 1) :
    ∃ A : ABP m,
      A.eval = signCircPoly c 0 ∧
      A.width ≤ 4 ∧
      A.size ≤ 3 * 4 ^ c.depth + 2 ∧
      A.maxEdgeSupport ≤ 1 ∧
      A.maxEdgeCoeff ≤ 1 ∧
      A.maxEdgeRepSize ≤ 4 := by
  let toQ : SignConst → ℚ := SignConst.toRing
  obtain ⟨e, heval, hdep⟩ := exists_arithExpr_of_program toQ c.program (c.outputs 0)
  have hcdep : c.program.wireDepths (c.outputs 0) ≤ c.depth :=
    (Circuit.depth_le_iff c).mp le_rfl 0
  have hed : e.depth ≤ c.depth := hdep.trans hcdep
  let Ms := benOrCleveMats toQ 0 2 1 e
  have hne : 0 < Ms.length := benOrCleveMats_pos toQ 0 2 1 e
  let IsUnitLinear : MvPolynomial (Fin m) ℚ → Prop := fun p =>
    p.totalDegree ≤ 1 ∧ p.support.card ≤ 1 ∧ maxCoeff p ≤ 1 ∧ polyRepSize p ≤ 4
  have hUL_zero : IsUnitLinear 0 := by
    refine ⟨by simp, by simp, by simp [maxCoeff_zero], ?_⟩
    simp [polyRepSize_eq_mul, maxCoeff_zero]
  have hUL_C_unit : ∀ q : ℚ, q = 0 ∨ q = 1 ∨ q = -1 → IsUnitLinear (C q) := by
    intro q hq
    rcases hq with rfl | rfl | rfl
    · simpa using hUL_zero
    · have hsupp : (C (1 : ℚ) : MvPolynomial (Fin m) ℚ).support = {0} := by
        ext α
        simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, Finset.mem_singleton]
        by_cases h : α = 0 <;> simp [h, Ne.symm]
      have hmc : maxCoeff (C (1 : ℚ) : MvPolynomial (Fin m) ℚ) ≤ 1 := by
        rw [maxCoeff_eq_sup, hsupp]; simp
      have hdeg0 : (C (1 : ℚ) : MvPolynomial (Fin m) ℚ).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      refine ⟨by omega, by rw [hsupp]; simp, hmc, ?_⟩
      rw [polyRepSize_eq_mul]
      have hlog : Nat.log 2 (maxCoeff (C (1 : ℚ) : MvPolynomial (Fin m) ℚ)) = 0 :=
        Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
      rw [hdeg0, hlog]; simp
    · have hsupp : (C (-1 : ℚ) : MvPolynomial (Fin m) ℚ).support = {0} := by
        ext α
        simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, Finset.mem_singleton]
        by_cases h : α = 0 <;> simp [h, Ne.symm]
      have hmc : maxCoeff (C (-1 : ℚ) : MvPolynomial (Fin m) ℚ) ≤ 1 := by
        rw [maxCoeff_eq_sup, hsupp]; simp
      have hdeg0 : (C (-1 : ℚ) : MvPolynomial (Fin m) ℚ).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      refine ⟨by omega, by rw [hsupp]; simp, hmc, ?_⟩
      rw [polyRepSize_eq_mul]
      have hlog : Nat.log 2 (maxCoeff (C (-1 : ℚ) : MvPolynomial (Fin m) ℚ)) = 0 :=
        Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
      rw [hdeg0, hlog]; simp
  have hUL_X_unit : ∀ (k : Fin m) (s : ℤ), s = 1 ∨ s = -1 →
      IsUnitLinear (C (s : ℚ) * X k) := by
    intro k s hs
    have hsne : (s : ℚ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hmon : C (s : ℚ) * X k = MvPolynomial.monomial (Finsupp.single k 1) (s : ℚ) := by
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    have hsupp : (C (s : ℚ) * X k).support = {Finsupp.single k 1} := by
      rw [hmon, MvPolynomial.support_monomial]
      simp [hsne]
    have hdeg1 : (C (s : ℚ) * X k).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
    have hmc : maxCoeff (C (s : ℚ) * X k) ≤ 1 := by
      rw [maxCoeff_eq_sup, hsupp, Finset.sup_singleton, hmon, MvPolynomial.coeff_monomial]
      rcases hs with rfl | rfl <;> simp
    refine ⟨hdeg1, by rw [hsupp]; simp, hmc, ?_⟩
    rw [polyRepSize_eq_mul]
    have hlog : Nat.log 2 (maxCoeff (C (s : ℚ) * X k)) = 0 :=
      Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
    have hcard : (C (s : ℚ) * X k).support.card = 1 := by rw [hsupp, Finset.card_singleton]
    rw [hcard, hlog]
    omega
  have hUL_all : ∀ M ∈ Ms, ∀ i j : Fin 3, IsUnitLinear (M i j) :=
    benOrCleveMats_entries toQ hUL_zero (by simpa using hUL_C_unit 1 (Or.inr (Or.inl rfl)))
      (fun sc s hs => hUL_C_unit (s * toQ sc) (by
        cases sc <;> rcases hs with rfl | rfl <;> simp [toQ]))
      hUL_X_unit 0 2 (by decide) 1 (Or.inl rfl) e
  have hdeg : ∀ M ∈ Ms, ∀ i j : Fin 3, (M i j).totalDegree ≤ 1 :=
    fun M hM i j => (hUL_all M hM i j).1
  let A := ABP.ofMatrix3List Ms hdeg
  refine ⟨A, ?_, (ABP.width_ofMatrix3List_le Ms hdeg).trans (by decide), ?_, ?_, ?_, ?_⟩
  · rw [ABP.eval_ofMatrix3List Ms hne hdeg, benOrCleveMats_prod toQ 0 2 (by decide) 1 e,
      elemMat_apply_off (by decide)]
    simpa [signCircPoly_eq_eval, Circuit.eval, toQ] using heval
  · have hlen : Ms.length ≤ 4 ^ c.depth :=
      (benOrCleveMats_length_le toQ 0 2 1 e).trans (Nat.pow_le_pow_right (by decide) hed)
    have hsz := ABP.size_ofMatrix3List_le Ms hdeg
    dsimp only [A]; omega
  · unfold ABP.maxEdgeSupport
    refine Finset.sup_le fun t _ => Finset.sup_le fun u _ => Finset.sup_le fun v _ =>
      (ABP.weight_ofMatrix3List_prop Ms hdeg hUL_all t u v).2.1
  · unfold ABP.maxEdgeCoeff
    refine Finset.sup_le fun t _ => Finset.sup_le fun u _ => Finset.sup_le fun v _ =>
      (ABP.weight_ofMatrix3List_prop Ms hdeg hUL_all t u v).2.2.1
  · unfold ABP.maxEdgeRepSize
    refine Finset.sup_le fun t _ => Finset.sup_le fun u _ => Finset.sup_le fun v _ =>
      (ABP.weight_ofMatrix3List_prop Ms hdeg hUL_all t u v).2.2.2

end Papers.arxiv_2504_17020
