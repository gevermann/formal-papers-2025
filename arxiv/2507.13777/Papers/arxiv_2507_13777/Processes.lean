module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Xueliang Li,
   "Intertwining local (adjacency) metric dimension with the clique number of a graph",
   arXiv:2507.13777 (v1), https://arxiv.org/abs/2507.13777v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2507_13777.Decomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Sequential Processes `1 .. (2ω - 3)`, `ξ_t` Bounds, and `ω(G) ≥ 4` Resolving Set

Formalizes Processes `1 .. 2ω(G) - 3`, the `ξ_t` inequalities, and the `ω(G) ≥ 4` local adjacency
resolving set and cardinality bound from Section 2 (lines 249–355) of `arXiv:2507.13777v1`.

## Main declarations

* `Papers.arxiv_2507_13777.tauSet`, `Papers.arxiv_2507_13777.starStagePairs`,
  `Papers.arxiv_2507_13777.runStarSteps`, `Papers.arxiv_2507_13777.processStarStage`,
  `Papers.arxiv_2507_13777.starSteps_final_empty`, `Papers.arxiv_2507_13777.starGroupSet`,
  `Papers.arxiv_2507_13777.connected_induce_step_one_five`, `Papers.arxiv_2507_13777.xiVal`.
* `Papers.arxiv_2507_13777.constructedResolvingSet`,
  `Papers.arxiv_2507_13777.isLocalAdjMetricGenerator_constructedResolvingSet`,
  `Papers.arxiv_2507_13777.card_constructedResolvingSet_mul_le`,
  `Papers.arxiv_2507_13777.card_constructedResolvingSet_le_real`,
  `Papers.arxiv_2507_13777.exists_finset_isLocalAdjMetricGenerator_of_four_le_cliqueNum`.

## Source correspondence

* `metric-dimension-GKL__18_7_2025_.tex` (`arXiv:2507.13777v1`),
  Section 2, lines 249–355: `tauSet` (line 249), Processes `1 .. ω-1` (lines 252–320), Processes
  `ω .. 2ω-3` (lines 321–335), `xiVal` bounds (lines 338–351), and main bound (lines 352–355).

## Formalization Notes

* Section 2, line 313 (Step `(Γ.6)`) writes `z ∈ [ω(G)]` instead of `z ∈ [ω(G) + 1]`; when the
  only cross-edge hits `x^Γ_{i, ω(G)+1} ∈ V(X_i^Γ) ⊆ S`, `z` ranges over `Fin (G.cliqueNum + 1)`.
* Section 2, line 327 (Step `(Γ.2)` at `Γ = 2ω(G) - 3`) writes `S = S ∪ K_{2ω(G)-1}(G)`; adding
  the edgeless stage `V_{2ω(G)-1}` violates line 354, so stage `2 * G.cliqueNum - 1` is omitted.
-/

public section
namespace Papers.arxiv_2507_13777
open SimpleGraph

section TauAndSteps
variable {V : Type*}

/-- Cross-edge block filter `τ_{i, ω(G)}(F, Yrem)` (Section 2, line 249). -/
noncomputable def tauSet (G : SimpleGraph V) (F : Finset V) (Yrem : Finset (Finset V)) :
    Finset (Finset V) := by classical exact Yrem.filter fun Y ↦ ∃ x ∈ F, ∃ y ∈ Y, G.Adj x y
@[simp] theorem mem_tauSet_iff {G : SimpleGraph V} {F Y : Finset V} {Yrem : Finset (Finset V)} :
    Y ∈ tauSet G F Yrem ↔ Y ∈ Yrem ∧ ∃ x ∈ F, ∃ y ∈ Y, G.Adj x y := by simp [tauSet]
theorem tauSet_subset (G : SimpleGraph V) (F : Finset V) (Yrem : Finset (Finset V)) :
    tauSet G F Yrem ⊆ Yrem := fun _ h ↦ (mem_tauSet_iff.mp h).1

/-- Sequential execution of star-stage steps, recording `(p, τ)` and updating `Yrem \ τ`. -/
noncomputable def runStarSteps (G : SimpleGraph V) : List (ℕ × Finset V) → Finset (Finset V) →
    List ((ℕ × Finset V) × Finset (Finset V)) × Finset (Finset V)
  | [], Yrem => ([], Yrem)
  | p :: ps, Yrem => by
      classical
      let τ := tauSet G p.2 Yrem; let r := runStarSteps G ps (Yrem \ τ); exact ((p, τ) :: r.1, r.2)
@[simp] theorem runStarSteps_nil (G : SimpleGraph V) (Yrem : Finset (Finset V)) :
    runStarSteps G [] Yrem = ([], Yrem) := by rfl
theorem runStarSteps_append (G : SimpleGraph V) (ps₁ ps₂ : List (ℕ × Finset V))
    (Yrem : Finset (Finset V)) : runStarSteps G (ps₁ ++ ps₂) Yrem =
      let r₁ := runStarSteps G ps₁ Yrem; let r₂ := runStarSteps G ps₂ r₁.2
      (r₁.1 ++ r₂.1, r₂.2) := by
  induction ps₁ generalizing Yrem with | nil => simp | cons _ _ ih => simp [runStarSteps, ih]
private lemma map_fst_runStarSteps (G : SimpleGraph V) (ps : List (ℕ × Finset V))
    (Yrem : Finset (Finset V)) : (runStarSteps G ps Yrem).1.map Prod.fst = ps := by
  induction ps generalizing Yrem with | nil => rfl | cons _ _ ih => simp [runStarSteps, ih]
private lemma mem_fst_runStarSteps {G : SimpleGraph V} {ps : List (ℕ × Finset V)}
    {Yrem : Finset (Finset V)} {e : (ℕ × Finset V) × Finset (Finset V)}
    (he : e ∈ (runStarSteps G ps Yrem).1) :
    e.1 ∈ ps ∧ e.2 ⊆ Yrem ∧ ∀ Y ∈ e.2, ∃ x ∈ e.1.2, ∃ y ∈ Y, G.Adj x y := by
  classical
  induction ps generalizing Yrem with
  | nil => simp at he
  | cons p _ ih =>
    rcases List.mem_cons.mp he with rfl | ht
    · exact ⟨List.mem_cons_self, tauSet_subset G p.2 Yrem, fun Y hY ↦ (mem_tauSet_iff.mp hY).2⟩
    · exact ⟨List.mem_cons_of_mem p (ih ht).1,
        fun Y hY ↦ (Finset.mem_sdiff.mp ((ih ht).2.1 hY)).1, (ih ht).2.2⟩
private lemma mem_snd_runStarSteps_iff {G : SimpleGraph V} {ps : List (ℕ × Finset V)}
    {Yrem : Finset (Finset V)} {Y : Finset V} :
    Y ∈ (runStarSteps G ps Yrem).2 ↔ Y ∈ Yrem ∧ ∀ p ∈ ps, ¬ ∃ x ∈ p.2, ∃ y ∈ Y, G.Adj x y := by
  classical
  induction ps generalizing Yrem with
  | nil => simp
  | cons _ _ ih =>
    simp only [runStarSteps, ih, Finset.mem_sdiff, mem_tauSet_iff, List.forall_mem_cons]
    exact ⟨fun ⟨⟨hY, hn⟩, hQ⟩ ↦ ⟨hY, fun h ↦ hn ⟨hY, h⟩, hQ⟩,
      fun ⟨hY, hn, hQ⟩ ↦ ⟨⟨hY, fun h ↦ hn h.2⟩, hQ⟩⟩
private lemma sum_card_runStarSteps (G : SimpleGraph V) (ps : List (ℕ × Finset V))
    (Yrem : Finset (Finset V)) : ((runStarSteps G ps Yrem).1.map fun e ↦ e.2.card).sum +
      (runStarSteps G ps Yrem).2.card = Yrem.card := by
  classical
  induction ps generalizing Yrem with
  | nil => simp
  | cons p _ ih =>
    simp only [runStarSteps, List.map_cons, List.sum_cons, Nat.add_assoc, ih,
      Finset.card_sdiff_of_subset (tauSet_subset G p.2 Yrem)]
    have := Finset.card_le_card (tauSet_subset G p.2 Yrem); omega
private lemma mem_union_or_snd_runStarSteps {G : SimpleGraph V} {ps : List (ℕ × Finset V)}
    {Yrem : Finset (Finset V)} {Y : Finset V} (hY : Y ∈ Yrem) :
    (∃ e ∈ (runStarSteps G ps Yrem).1, Y ∈ e.2) ∨ Y ∈ (runStarSteps G ps Yrem).2 := by
  classical
  induction ps generalizing Yrem with
  | nil => exact Or.inr hY
  | cons p _ ih =>
    simp only [runStarSteps]
    exact if hτ : Y ∈ tauSet G p.2 Yrem then
        Or.inl ⟨(p, tauSet G p.2 Yrem), List.mem_cons_self, hτ⟩
      else (ih (Finset.mem_sdiff.mpr ⟨hY, hτ⟩)).imp
        (fun ⟨e, he, hYe⟩ ↦ ⟨e, List.mem_cons_of_mem _ he, hYe⟩) id
private lemma exists_boundary_edge_of_walk {G : SimpleGraph V} {Y : Finset V} {u z : V}
    (w : G.Walk u z) (hu : u ∈ Y) (hz : z ∉ Y) : ∃ y ∈ Y, ∃ v ∉ Y, G.Adj y v := by
  classical
  induction w with
  | nil => exact (hz hu).elim
  | @cons a b _ hadj _ ih => exact if hb : b ∈ Y then ih hb hz else ⟨a, hu, b, hb, hadj⟩
/-- For a nonempty clique block `X`, erase one canonical vertex `x₀ ∈ X` (line 331). -/
noncomputable def upperCliqueBlockSet (X : Finset V) : Finset V := by
  classical exact if hne : X.Nonempty then X.erase hne.choose else ∅
private lemma exists_mem_clique_adj_not_adj {G : SimpleGraph V} {C : Set V} {u v : V}
    (hC : G.IsClique C) (hu : u ∈ C) (hadj : G.Adj u v) (hnot : ¬ G.IsClique (insert v C)) :
    ∃ w ∈ C, w ≠ u ∧ G.Adj w u ∧ ¬ G.Adj w v := by
  classical
  by_contra! hall; exact hnot (hC.insert fun w hw _ ↦
    if hwu : w = u then hwu ▸ hadj.symm else (hall w hw hwu (hC hw hu hwu)).symm)
private lemma card_sdiff_pair [DecidableEq V] {X : Finset V} {a b : V}
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) : (X \ {a, b}).card = X.card - 2 := by
  rw [Finset.card_sdiff_of_subset (Finset.insert_subset_iff.mpr
    ⟨ha, Finset.singleton_subset_iff.mpr hb⟩), Finset.card_pair hab]
private lemma eq_of_erase_sub [DecidableEq V] {X RS : Finset V} {a z : V} (hsub : X.erase a ⊆ RS)
    (hzX : z ∈ X) (hzS : z ∉ (RS : Set V)) : z = a := by
  by_contra h; exact hzS (Finset.mem_coe.mpr (hsub (Finset.mem_erase.mpr ⟨h, hzX⟩)))
private lemma eq_or_eq_of_sdiff_pair_sub [DecidableEq V] {X RS : Finset V} {a b z : V}
    (hsub : X \ {a, b} ⊆ RS) (hzX : z ∈ X) (hzS : z ∉ (RS : Set V)) : z = a ∨ z = b := by
  by_contra h; push Not at h
  exact hzS (Finset.mem_coe.mpr (hsub (Finset.mem_sdiff.mpr ⟨hzX, by simp [h]⟩)))
private lemma subset_foldr_union_of_mem {α : Type*} [DecidableEq V] (f : α → Finset V)
    {l : List α} {a : α} (ha : a ∈ l) : f a ⊆ l.foldr (fun x acc ↦ f x ∪ acc) ∅ := by
  induction l with
  | nil => simp at ha
  | cons _ _ ih =>
    rcases List.mem_cons.mp ha with rfl | hs
    · exact Finset.subset_union_left
    · exact (ih hs).trans Finset.subset_union_right
private lemma mul_card_foldr_union_le {α : Type*} [DecidableEq V] {a b : ℕ} (f : α → Finset V)
    (g : α → ℕ) (l : List α) (h : ∀ x ∈ l, a * (f x).card ≤ b * g x) :
    a * (l.foldr (fun x acc ↦ f x ∪ acc) ∅).card ≤ b * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x _ ih =>
    refine (Nat.mul_le_mul_left a (Finset.card_union_le _ _)).trans ?_
    rw [Nat.mul_add, List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))
private lemma sum_star_weights_eq (ω : ℕ) (steps : List ((ℕ × Finset V) × Finset (Finset V))) :
    (steps.map fun e ↦ ω * (e.2.card + 1) + 1).sum =
      steps.length * (ω + 1) + (steps.map fun e ↦ e.2.card).sum * ω := by
  induction steps with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
end TauAndSteps

/-- Auxiliary quantity `ξ_t = ((ω - 2)/(ω - 1)) * (ω * (t + 1) + 1)` from Section 2, line 339. -/
noncomputable def xiVal (ω t : ℕ) : ℝ :=
  ((ω : ℝ) - 2) / ((ω : ℝ) - 1) * ((ω : ℝ) * ((t : ℝ) + 1) + 1)
theorem xiVal_def (ω t : ℕ) :
    xiVal ω t = ((ω : ℝ) - 2) / ((ω : ℝ) - 1) * ((ω : ℝ) * ((t : ℝ) + 1) + 1) := by rfl
private lemma le_xiVal_of_mul_le {ω t : ℕ} {x : ℝ} (hω : 4 ≤ ω)
    (h : ((ω : ℝ) - 1) * x ≤ ((ω : ℝ) - 2) * ((ω : ℝ) * ((t : ℝ) + 1) + 1)) : x ≤ xiVal ω t := by
  have hw4 : (4 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
  rw [xiVal, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
theorem xiVal_ge_of_zero {ω : ℕ} (hω : 4 ≤ ω) : (ω : ℝ) - 1 ≤ xiVal ω 0 :=
  le_xiVal_of_mul_le hω (by have : (4 : ℝ) ≤ ω := Nat.ofNat_le_cast.mpr hω; push_cast; nlinarith)
theorem xiVal_ge_of_one {ω : ℕ} (hω : 4 ≤ ω) : 2 * (ω : ℝ) - 2 ≤ xiVal ω 1 :=
  le_xiVal_of_mul_le hω (by have : (4 : ℝ) ≤ ω := Nat.ofNat_le_cast.mpr hω; push_cast; nlinarith)
theorem xiVal_ge_of_two {ω : ℕ} (hω : 4 ≤ ω) : 3 * (ω : ℝ) - 4 ≤ xiVal ω 2 :=
  le_xiVal_of_mul_le hω (by have : (4 : ℝ) ≤ ω := Nat.ofNat_le_cast.mpr hω; push_cast; nlinarith)
theorem xiVal_ge_of_three_le {ω t : ℕ} (hω : 4 ≤ ω) (ht : 3 ≤ t) :
    (ω : ℝ) * ((t : ℝ) + 1) - 2 * (t : ℝ) + 1 ≤ xiVal ω t := le_xiVal_of_mul_le hω (by
  have := Nat.ofNat_le_cast (α := ℝ).mpr hω; have := Nat.ofNat_le_cast (α := ℝ).mpr ht; nlinarith)
theorem cliqueNum_sub_one_mul_pred_le {ω r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : r ≤ ω - 1) :
    (ω - 1) * (r - 1) ≤ (ω - 2) * r := by
  have hrw : r + 1 ≤ ω := by omega
  zify [show 1 ≤ ω by omega, show 2 ≤ ω by omega, show 1 ≤ r by omega] at hr_lo hrw ⊢; nlinarith
theorem sub_one_le_cliqueNum_ratio_mul {ω r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : r ≤ ω - 1) :
    (r : ℝ) - 1 ≤ ((ω : ℝ) - 2) / ((ω : ℝ) - 1) * (r : ℝ) := by
  have hr2 : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr_lo
  have hrw : (r : ℝ) + 1 ≤ ω := by exact_mod_cast (show r + 1 ≤ ω by omega)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith

section StepOneFive
variable {V : Type*} [Fintype V]
/-- **Step `(1.5)` connectedness** (line 269): `G[(X \ {x_{l₁}}) ∪ Y₁ ∪ Y₂]` is connected. -/
theorem connected_induce_step_one_five [DecidableEq V] {G : SimpleGraph V} (hω : 4 ≤ G.cliqueNum)
    {X Y₁ Y₂ : Finset V} (hX : X ∈ stageBlocks G 1) (hY₁ : Y₁ ∈ stageBlocks G G.cliqueNum)
    (hY₂ : Y₂ ∈ stageBlocks G G.cliqueNum) {a₁ a₂ l₁ : Fin (G.cliqueNum + 1)} (hl₁_a₁ : l₁ ≠ a₁)
    (hl₁_a₂ : l₁ ≠ a₂) (hedg₁ : ∃ y ∈ Y₁, G.Adj (starVertex hX (by omega) a₁) y)
    (hedg₂ : ∃ y ∈ Y₂, G.Adj (starVertex hX (by omega) a₂) y) : (G.induce
      (((X.erase (starVertex hX (by omega) l₁)) ∪ Y₁ ∪ Y₂ : Finset V) : Set V)).Connected := by
  have hΓ : 1 < G.cliqueNum := by omega
  let Uf : Finset V := (X.erase (starVertex hX hΓ l₁)) ∪ Y₁ ∪ Y₂
  let mkU : ∀ {z}, z ∈ Uf → (Uf : Set V) := fun hz ↦ ⟨_, Finset.mem_coe.mpr hz⟩
  let c : Fin (G.cliqueNum + 1) := if l₁ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hc : c ≠ l₁ ∧ c.val < G.cliqueNum - 1 := by
    by_cases h0 : l₁ = ⟨0, by omega⟩ <;> simp only [c, h0, ↓reduceIte]
    exacts [⟨fun h ↦ absurd (congrArg Fin.val h) (by simp), by omega⟩, ⟨Ne.symm h0, by omega⟩]
  have hhub_U : starVertex hX hΓ c ∈ Uf := Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_erase.mpr ⟨(starVertex_injective hX hΓ).ne hc.1, starVertex_mem hX hΓ c⟩))
  have reach_X : ∀ {x} (hx : x ∈ X.erase (starVertex hX hΓ l₁)), (G.induce (Uf : Set V)).Reachable
      (mkU hhub_U) (mkU (Finset.mem_union_left _ (Finset.mem_union_left _ hx))) := by
    intro x hx; by_cases hxh : x = starVertex hX hΓ c
    · subst hxh; exact Reachable.refl _
    · obtain ⟨k, rfl⟩ := exists_starVertex_eq hX hΓ (Finset.mem_of_mem_erase hx)
      refine Adj.reachable (G := G.induce (Uf : Set V)) ((starVertex_adj_iff hX hΓ c k).mpr ?_)
      by_cases hk : k.val < G.cliqueNum
      · exact completeSubStar_adj_of_lt (fun h ↦ hxh (congrArg _ h.symm)) (by omega) hk
      · rw [show k = ⟨G.cliqueNum, Nat.lt_succ_self _⟩ from
            Fin.ext (by have := k.isLt; dsimp only; omega),
          adj_comm, completeSubStar_last_adj_iff (by omega) (by omega)]; exact hc.2
  have reach_Y : ∀ {Y} (hY : Y ∈ stageBlocks G G.cliqueNum) (hYU : Y ⊆ Uf) {a} (hla : l₁ ≠ a)
      (hedg : ∃ y ∈ Y, G.Adj (starVertex hX hΓ a) y) {y} (hy : y ∈ Y),
      (G.induce (Uf : Set V)).Reachable (mkU hhub_U) (mkU (hYU hy)) := by
    intro Y hY hYU a hla ⟨y₀, hy₀, hadj₀⟩ y hy
    have hr1 := (reach_X (Finset.mem_erase.mpr
      ⟨(starVertex_injective hX hΓ).ne hla.symm, starVertex_mem hX hΓ a⟩)).trans
      (Adj.reachable (G := G.induce (Uf : Set V)) (v := mkU (hYU hy₀)) hadj₀)
    by_cases hyy₀ : y = y₀
    · subst hyy₀; exact hr1
    · obtain ⟨-, hY_cl⟩ := (isStageBlock_of_ge le_rfl).mp (isStageBlock_of_mem_stageBlocks hY)
      exact hr1.trans (Adj.reachable (G := G.induce (Uf : Set V)) (hY_cl hy₀ hy (Ne.symm hyy₀)))
  have reach_all : ∀ u : (Uf : Set V), (G.induce (Uf : Set V)).Reachable (mkU hhub_U) u := by
    rintro ⟨u, hu⟩; rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with hu1 | huY₂
    · exact (Finset.mem_union.mp hu1).elim reach_X (reach_Y hY₁
        (fun _ hz ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hz)) hl₁_a₁ hedg₁)
    · exact reach_Y hY₂ (fun _ hz ↦ Finset.mem_union_right _ hz) hl₁_a₂ hedg₂ huY₂
  exact { preconnected := fun u v ↦ (reach_all u).symm.trans (reach_all v)
          nonempty := ⟨mkU hhub_U⟩ }
end StepOneFive

section FiniteGraphProcesses
variable {V : Type*} [Fintype V]
/-- Ordered list of all star-stage `(Γ, X)` pairs across `1 ≤ Γ < G.cliqueNum`. -/
noncomputable def starStagePairs (G : SimpleGraph V) : List (ℕ × Finset V) :=
  (List.range' 1 (G.cliqueNum - 1)).flatMap fun Γ ↦ (stageBlocks G Γ).toList.map (Γ, ·)
@[simp] theorem mem_starStagePairs_iff {G : SimpleGraph V} {p : ℕ × Finset V} :
    p ∈ starStagePairs G ↔ (1 ≤ p.1 ∧ p.1 < G.cliqueNum) ∧ p.2 ∈ stageBlocks G p.1 := by
  rcases p with ⟨Γ, X⟩; simp only [starStagePairs, List.mem_flatMap, List.mem_range'_1,
    List.mem_map, Finset.mem_toList, Prod.mk.injEq]
  exact ⟨fun ⟨s, ⟨h1, h2⟩, Y, hY, hs, hXY⟩ ↦ by subst hs hXY; exact ⟨⟨h1, by omega⟩, hY⟩,
    fun ⟨⟨h1, h2⟩, hX⟩ ↦ ⟨Γ, ⟨h1, by omega⟩, X, hX, rfl, rfl⟩⟩
private lemma length_starStagePairs (G : SimpleGraph V) (hω : 2 ≤ G.cliqueNum) :
    (starStagePairs G).length = ∑ s ∈ Finset.Icc 1 (G.cliqueNum - 1), (stageBlocks G s).card := by
  rw [starStagePairs, List.length_flatMap,
    List.map_congr_left (g := fun s ↦ (stageBlocks G s).card) (fun s _ ↦ by simp),
    ← List.sum_toFinset _ List.nodup_range']
  congr 1; ext s; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega
/-- Execution of the `Γ`-th star process across all blocks `X ∈ stageBlocks G Γ`. -/
noncomputable def processStarStage (G : SimpleGraph V) (Γ : ℕ) (Yrem : Finset (Finset V)) :
    List ((ℕ × Finset V) × Finset (Finset V)) × Finset (Finset V) :=
  runStarSteps G ((stageBlocks G Γ).toList.map (Γ, ·)) Yrem
/-- Stage-by-stage sequential execution of `processStarStage` over a list of stages `Γs`. -/
noncomputable def runStarProcesses (G : SimpleGraph V) : List ℕ → Finset (Finset V) →
    List ((ℕ × Finset V) × Finset (Finset V)) × Finset (Finset V)
  | [], Yrem => ([], Yrem)
  | Γ :: Γs, Yrem =>
      let r₁ := processStarStage G Γ Yrem; let r₂ := runStarProcesses G Γs r₁.2
      (r₁.1 ++ r₂.1, r₂.2)
/-- Process `1` followed by `2 .. ω - 1` equals `runStarSteps` on `starStagePairs G`. -/
theorem processStarStage_one_then_rest (G : SimpleGraph V) (hω : 2 ≤ G.cliqueNum) :
    (let r₁ := processStarStage G 1 (stageBlocks G G.cliqueNum)
     let r₂ := runStarProcesses G (List.range' 2 (G.cliqueNum - 2)) r₁.2
     (r₁.1 ++ r₂.1, r₂.2)) = runStarSteps G (starStagePairs G) (stageBlocks G G.cliqueNum) := by
  have hflat : ∀ (Γs : List ℕ) (Yrem : Finset (Finset V)), runStarProcesses G Γs Yrem =
      runStarSteps G (Γs.flatMap fun Γ ↦ (stageBlocks G Γ).toList.map (Γ, ·)) Yrem := by
    intro Γs; induction Γs with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; simp [runStarProcesses, processStarStage, List.flatMap_cons,
        runStarSteps_append, ih]
  change runStarProcesses G (1 :: List.range' 2 (G.cliqueNum - 2)) (stageBlocks G G.cliqueNum) = _
  rw [show 1 :: List.range' 2 (G.cliqueNum - 2) = List.range' 1 (G.cliqueNum - 1) by
    rw [show G.cliqueNum - 1 = (G.cliqueNum - 2) + 1 by omega, List.range'_succ],
    hflat, starStagePairs]
/-- Exhaustion of `K_{ω(G)}(G)` after Processes `1, ..., ω(G) - 1` (`G.Connected`, `2 ≤ ω`). -/
theorem starSteps_final_empty {G : SimpleGraph V} (hω : 2 ≤ G.cliqueNum) (hconn : G.Connected)
    (hn : G.cliqueNum + 1 ≤ Fintype.card V) :
    (runStarSteps G (starStagePairs G) (stageBlocks G G.cliqueNum)).2 = ∅ := by
  classical
  refine Finset.eq_empty_iff_forall_notMem.mpr fun Y hY_end ↦ ?_
  obtain ⟨hY, hno_star⟩ := mem_snd_runStarSteps_iff.mp hY_end
  obtain ⟨y₀, hy₀⟩ := (isStageBlock_of_mem_stageBlocks hY).nonempty (by omega) (by omega)
  obtain ⟨hY_c, -⟩ := (isStageBlock_of_ge le_rfl).mp (isStageBlock_of_mem_stageBlocks hY)
  obtain ⟨z, hz⟩ : ∃ z : V, z ∉ Y := by
    by_contra! hall
    have := Finset.card_univ (α := V) ▸ congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
    omega
  obtain ⟨y, hy, v, hvY, hadj⟩ :=
    exists_boundary_edge_of_walk (hconn.preconnected y₀ z).some hy₀ hz
  obtain ⟨s, hs_Icc, hv_st⟩ := Finset.mem_biUnion.mp
    ((biUnion_stageVerts_eq_univ (G := G) (by omega)).symm ▸ Finset.mem_univ v)
  obtain ⟨X, hX, hvX⟩ := mem_stageVerts_iff.mp hv_st
  by_cases hs_lt : s < G.cliqueNum
  · exact hno_star (s, X) (mem_starStagePairs_iff (p := (s, X)).mpr
      ⟨⟨(Finset.mem_Icc.mp hs_Icc).1, hs_lt⟩, hX⟩) ⟨v, hvX, y, hy, hadj.symm⟩
  · exact claim_IV_remVerts hω hY hy (remVerts_anti G (by omega) (not_lt.mp hs_lt)
      (subset_remVerts_of_mem_stageBlocks hX hvX)) hvY hadj
private lemma exists_starVertex_adj_of_edge {G : SimpleGraph V} {Γ : ℕ} {X Y : Finset V}
    (hX : X ∈ stageBlocks G Γ) (hΓ : Γ < G.cliqueNum) (hedg : ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) :
    ∃ a : Fin (G.cliqueNum + 1), ∃ y ∈ Y, G.Adj (starVertex hX hΓ a) y := by
  obtain ⟨x, hx, y, hy, hadj⟩ := hedg
  obtain ⟨a, rfl⟩ := exists_starVertex_eq hX hΓ hx; exact ⟨a, y, hy, hadj⟩
private noncomputable def starCliquePair {G : SimpleGraph V} {Γ : ℕ} {X Y : Finset V}
    (hΓ1 : 1 ≤ Γ) (hΓ : Γ < G.cliqueNum) (hX : X ∈ stageBlocks G Γ)
    (hY : Y ∈ stageBlocks G G.cliqueNum) (hedg : ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) :
    {p : V × V // p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2 ∧
      G.Adj (starVertex hX hΓ (exists_starVertex_adj_of_edge hX hΓ hedg).choose) p.1 ∧
      ¬ G.Adj (starVertex hX hΓ (exists_starVertex_adj_of_edge hX hΓ hedg).choose) p.2 ∧
      Nonempty (pathGraph 3 ≃g G.induce
        ({starVertex hX hΓ (exists_starVertex_adj_of_edge hX hΓ hedg).choose,
          p.1, p.2} : Set V))} :=
  let he := exists_starVertex_adj_of_edge hX hΓ hedg
  let h := exists_pair_induced_pathGraph_three_of_edge hΓ1 hΓ hX hY
    (starVertex_mem hX hΓ he.choose) he.choose_spec
  let q := h.choose_spec.2
  ⟨(h.choose, q.choose), h.choose_spec.1, q.choose_spec.1, q.choose_spec.2⟩
private lemma exists_avoidIdx {G : SimpleGraph V} {Γ : ℕ} {X : Finset V} {τ : Finset (Finset V)}
    (hω : 4 ≤ G.cliqueNum) (hΓ : Γ < G.cliqueNum) (hX : X ∈ stageBlocks G Γ)
    (hτ_adj : ∀ Y ∈ τ, ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) (hcard : τ.card ≤ 2) :
    ∃ l₁ : Fin (G.cliqueNum + 1), l₁.val < G.cliqueNum ∧ ∀ (Y : Finset V) (hY : Y ∈ τ),
      l₁ ≠ (exists_starVertex_adj_of_edge hX hΓ (hτ_adj Y hY)).choose := by
  let base : Finset (Fin (G.cliqueNum + 1)) := Finset.univ.erase ⟨G.cliqueNum, Nat.lt_succ_self _⟩
  let bad := τ.attach.image fun u ↦ (exists_starVertex_adj_of_edge hX hΓ (hτ_adj u.1 u.2)).choose
  have hnsub : ¬ base ⊆ bad := fun h ↦ by
    have hb : base.card = G.cliqueNum := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hd : bad.card ≤ 2 := Finset.card_image_le.trans (by rw [Finset.card_attach]; exact hcard)
    have := Finset.card_le_card h; omega
  obtain ⟨l₁, hl₁_base, hl₁_not_bad⟩ := Finset.not_subset.mp hnsub
  have hl₁_ne : l₁ ≠ ⟨G.cliqueNum, Nat.lt_succ_self _⟩ := (Finset.mem_erase.mp hl₁_base).1
  exact ⟨l₁, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp l₁.isLt) fun h ↦ hl₁_ne (Fin.ext h),
    fun Y hY hEq ↦ hl₁_not_bad (Finset.mem_image.mpr ⟨⟨Y, hY⟩, Finset.mem_attach _ _, hEq.symm⟩)⟩
private def zIdx1 (ω Γ : ℕ) : ℕ := if Γ = 1 then ω - 1 else ω - Γ - 1
private def zIdx2 (ω Γ : ℕ) : ℕ := if Γ = 1 then ω else ω - Γ
private lemma zIdx_spec {ω Γ : ℕ} (hΓ : Γ < ω) :
    zIdx1 ω Γ < ω + 1 ∧ zIdx2 ω Γ < ω + 1 ∧ zIdx1 ω Γ ≠ zIdx2 ω Γ := by
  simp only [zIdx1, zIdx2]; split_ifs <;> omega
private noncomputable def starGroupXPart {G : SimpleGraph V} {Γ : ℕ} {X : Finset V}
    {τ : Finset (Finset V)} (hω : 4 ≤ G.cliqueNum) (hΓ : Γ < G.cliqueNum)
    (hX : X ∈ stageBlocks G Γ) (hτ_adj : ∀ Y ∈ τ, ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) : Finset V := by
  classical
  exact if τ.card = 0 then X \ {starVertex hX hΓ ⟨zIdx1 G.cliqueNum Γ, (zIdx_spec hΓ).1⟩,
      starVertex hX hΓ ⟨zIdx2 G.cliqueNum Γ, (zIdx_spec hΓ).2.1⟩}
  else if hle : τ.card ≤ 2 then
    X.erase (starVertex hX hΓ (exists_avoidIdx hω hΓ hX hτ_adj hle).choose)
  else X
/-- Local vertex subset added to `S` for `(X, τ)` in Processes `1` and `Γ` (lines 256–319). -/
noncomputable def starGroupSet {G : SimpleGraph V} {Γ : ℕ} {X : Finset V} {τ : Finset (Finset V)}
    (hω : 4 ≤ G.cliqueNum) (hΓ1 : 1 ≤ Γ) (hΓ : Γ < G.cliqueNum) (hX : X ∈ stageBlocks G Γ)
    (hτ_sub : τ ⊆ stageBlocks G G.cliqueNum)
    (hτ_adj : ∀ Y ∈ τ, ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) : Finset V := by
  classical
  exact starGroupXPart hω hΓ hX hτ_adj ∪ τ.attach.biUnion fun ⟨Y, hY⟩ ↦
    let p := (starCliquePair hΓ1 hΓ hX (hτ_sub hY) (hτ_adj Y hY)).1; Y \ {p.1, p.2}
/-- Exact cardinality of `starGroupSet` across the four `τ.card` regimes (`4 ≤ G.cliqueNum`). -/
theorem card_starGroupSet {G : SimpleGraph V} {Γ : ℕ} {X : Finset V} {τ : Finset (Finset V)}
    (hω : 4 ≤ G.cliqueNum) (hΓ1 : 1 ≤ Γ) (hΓ : Γ < G.cliqueNum) (hX : X ∈ stageBlocks G Γ)
    (hτ_sub : τ ⊆ stageBlocks G G.cliqueNum) (hτ_adj : ∀ Y ∈ τ, ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) :
    (starGroupSet hω hΓ1 hΓ hX hτ_sub hτ_adj).card = if τ.card = 0 then G.cliqueNum - 1
      else if τ.card = 1 then 2 * G.cliqueNum - 2 else if τ.card = 2 then 3 * G.cliqueNum - 4
      else G.cliqueNum * (τ.card + 1) - 2 * τ.card + 1 := by
  classical
  have hX_c : X.card = G.cliqueNum + 1 := by
    simpa [hΓ] using (isStageBlock_of_mem_stageBlocks hX).card_eq
  have hdisj : Disjoint (starGroupXPart hω hΓ hX hτ_adj) (τ.attach.biUnion fun ⟨Y, hY⟩ ↦
      let p := (starCliquePair hΓ1 hΓ hX (hτ_sub hY) (hτ_adj Y hY)).1; Y \ {p.1, p.2}) := by
    rw [Finset.disjoint_left]; intro v hvX hvTau
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hvTau
    obtain ⟨Y, hY, hvY⟩ := hvTau; simp only [starGroupXPart] at hvX
    have hvX' : v ∈ X := by
      split_ifs at hvX; exacts [Finset.sdiff_subset hvX, Finset.mem_of_mem_erase hvX, hvX]
    exact Finset.disjoint_left.mp (disjoint_of_mem_stageBlocks_of_lt hΓ1 hΓ hX (hτ_sub hY))
      hvX' (Finset.sdiff_subset hvY)
  rw [starGroupSet, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ ↦ G.cliqueNum - 2) fun ⟨Y, hY⟩ _ ↦ by
      obtain ⟨hy₁, hy₂, hne, -⟩ := (starCliquePair hΓ1 hΓ hX (hτ_sub hY) (hτ_adj Y hY)).2
      have := ((isStageBlock_of_ge le_rfl).mp (isStageBlock_of_mem_stageBlocks (hτ_sub hY))).1
      rw [card_sdiff_pair hy₁ hy₂ hne]; omega, Finset.sum_const, Finset.card_attach, smul_eq_mul]
    have hcard_X : (starGroupXPart hω hΓ hX hτ_adj).card = if τ.card = 0 then G.cliqueNum - 1
        else if τ.card ≤ 2 then G.cliqueNum else G.cliqueNum + 1 := by
      simp only [starGroupXPart]; split_ifs
      · rw [card_sdiff_pair (starVertex_mem hX hΓ _) (starVertex_mem hX hΓ _)
          ((starVertex_injective hX hΓ).ne fun h ↦ (zIdx_spec hΓ).2.2 (congrArg Fin.val h)), hX_c]
        omega
      · rw [Finset.card_erase_of_mem (starVertex_mem hX hΓ _), hX_c]; omega
      · exact hX_c
    rw [hcard_X]
    by_cases h0 : τ.card = 0; · simp [h0]
    by_cases h1 : τ.card = 1; · simp [h1]; omega
    by_cases h2 : τ.card = 2; · simp [h2]; omega
    have ht3 : 3 ≤ τ.card := by omega
    simp only [h0, h1, h2, show ¬ τ.card ≤ 2 by omega, ↓reduceIte]
    zify [show 2 ≤ G.cliqueNum by omega, show 2 * τ.card ≤ G.cliqueNum * (τ.card + 1) by nlinarith]
    ring
  · rintro ⟨Y₁, hY₁⟩ _ ⟨Y₂, hY₂⟩ _ hne; exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
      (disjoint_of_mem_stageBlocks (hτ_sub hY₁) (hτ_sub hY₂) fun h ↦ hne (Subtype.ext h))
/-- Cross-multiplied `ℕ` bound for `starGroupSet` matching `xiVal_ge_of_*` (`4 ≤ G.cliqueNum`). -/
theorem mul_card_starGroupSet_le {G : SimpleGraph V} {Γ : ℕ} {X : Finset V} {τ : Finset (Finset V)}
    (hω : 4 ≤ G.cliqueNum) (hΓ1 : 1 ≤ Γ) (hΓ : Γ < G.cliqueNum) (hX : X ∈ stageBlocks G Γ)
    (hτ_sub : τ ⊆ stageBlocks G G.cliqueNum) (hτ_adj : ∀ Y ∈ τ, ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) :
    (G.cliqueNum - 1) * (starGroupSet hω hΓ1 hΓ hX hτ_sub hτ_adj).card ≤
      (G.cliqueNum - 2) * (G.cliqueNum * (τ.card + 1) + 1) := by
  rw [card_starGroupSet hω hΓ1 hΓ hX hτ_sub hτ_adj]; have h1w : 1 ≤ G.cliqueNum := by omega
  have hw4 : (4 : ℤ) ≤ G.cliqueNum := by exact_mod_cast hω
  have h2w : 2 ≤ G.cliqueNum := by omega
  split_ifs with h0 h1 h2
  · rw [h0]; zify [h1w, h2w]; nlinarith
  · rw [h1]; zify [h1w, h2w, show 2 ≤ 2 * G.cliqueNum by omega]; nlinarith
  · rw [h2]; zify [h1w, h2w, show 4 ≤ 3 * G.cliqueNum by omega]; nlinarith
  · have ht3 : 3 ≤ τ.card := by omega
    have ht3z : (3 : ℤ) ≤ τ.card := Nat.ofNat_le_cast.mpr ht3
    zify [h1w, h2w, show 2 * τ.card ≤ G.cliqueNum * (τ.card + 1) by nlinarith]; nlinarith
/-- Union of `X \ {x₀}` across stages `G.cliqueNum + 1 ≤ s ≤ 2 * G.cliqueNum - 2`. -/
noncomputable def upperCliqueSet (G : SimpleGraph V) : Finset V := by
  classical exact (Finset.Icc (G.cliqueNum + 1) (2 * G.cliqueNum - 2)).biUnion fun s ↦
    (stageBlocks G s).biUnion upperCliqueBlockSet
/-- Full resolving set `S` constructed across all `2 * G.cliqueNum - 3` processes (`4 ≤ ω`). -/
noncomputable def constructedResolvingSet (G : SimpleGraph V) : Finset V := by
  classical
  exact if hω : 4 ≤ G.cliqueNum then
    let steps := (runStarSteps G (starStagePairs G) (stageBlocks G G.cliqueNum)).1
    steps.attach.foldr (fun ⟨_, he⟩ acc ↦
      let hm := mem_fst_runStarSteps he; let hp := mem_starStagePairs_iff.mp hm.1
      starGroupSet hω hp.1.1 hp.1.2 hp.2 hm.2.1 hm.2.2 ∪ acc) ∅ ∪ upperCliqueSet G
  else ∅
private lemma resolve_ordered_stages {G : SimpleGraph V} (hconn : G.Connected)
    (hω : 4 ≤ G.cliqueNum) (hn : G.cliqueNum + 1 ≤ Fintype.card V) {s₁ s₂ : ℕ} {X₁ X₂ : Finset V}
    {u v : V} (hs₁ : s₁ ∈ Finset.Icc 1 (2 * G.cliqueNum - 1))
    (hs₂ : s₂ ∈ Finset.Icc 1 (2 * G.cliqueNum - 1)) (hs₁₂ : s₁ ≤ s₂)
    (hX₁ : X₁ ∈ stageBlocks G s₁) (hX₂ : X₂ ∈ stageBlocks G s₂) (huX₁ : u ∈ X₁) (hvX₂ : v ∈ X₂)
    (huS : u ∉ (constructedResolvingSet G : Set V)) (hvS : v ∉ (constructedResolvingSet G : Set V))
    (hadj : G.Adj u v) : ∃ w ∈ (constructedResolvingSet G : Set V), G.Adj w u ↔ ¬ G.Adj w v := by
  classical
  let RS := constructedResolvingSet G
  have star_sub :
      ∀ {e} (he : e ∈ (runStarSteps G (starStagePairs G) (stageBlocks G G.cliqueNum)).1)
      (h1 : 1 ≤ e.1.1) (h2 : e.1.1 < G.cliqueNum) (hX : e.1.2 ∈ stageBlocks G e.1.1)
      (hsub : e.2 ⊆ stageBlocks G G.cliqueNum)
      (hadj' : ∀ Y ∈ e.2, ∃ x ∈ e.1.2, ∃ y ∈ Y, G.Adj x y),
      starGroupSet hω h1 h2 hX hsub hadj' ⊆ RS := by
    intro e he _ _ _ _ _ z hz
    simp only [RS, constructedResolvingSet, hω, ↓reduceDIte, Finset.mem_union]
    let steps := (runStarSteps G (starStagePairs G) (stageBlocks G G.cliqueNum)).1
    exact Or.inl (subset_foldr_union_of_mem (fun ⟨_, hx⟩ ↦
      let hm := mem_fst_runStarSteps hx; let hp := mem_starStagePairs_iff.mp hm.1
      starGroupSet hω hp.1.1 hp.1.2 hp.2 hm.2.1 hm.2.2) (List.mem_attach steps ⟨e, he⟩) hz)
  obtain ⟨hs₁_lo, hs₁_hi⟩ := Finset.mem_Icc.mp hs₁
  by_cases hlt : s₁ < G.cliqueNum
  · have hp_mem : (s₁, X₁) ∈ (runStarSteps G (starStagePairs G)
        (stageBlocks G G.cliqueNum)).1.map Prod.fst := by
      rw [map_fst_runStarSteps]; exact mem_starStagePairs_iff.mpr ⟨⟨hs₁_lo, hlt⟩, hX₁⟩
    obtain ⟨⟨_, τ⟩, he, rfl⟩ := List.mem_map.mp hp_mem
    obtain ⟨-, hτ_sub, hτ_adj⟩ := mem_fst_runStarSteps he
    have hX_sub : starGroupXPart hω hlt hX₁ hτ_adj ⊆ RS :=
      Finset.subset_union_left.trans (star_sub he hs₁_lo hlt hX₁ hτ_sub hτ_adj)
    simp only [starGroupXPart] at hX_sub; split_ifs at hX_sub with h0 hle
    · let j₁ : Fin (G.cliqueNum + 1) := ⟨zIdx1 G.cliqueNum s₁, (zIdx_spec hlt).1⟩
      let j₂ : Fin (G.cliqueNum + 1) := ⟨zIdx2 G.cliqueNum s₁, (zIdx_spec hlt).2.1⟩
      have hKsub : X₁ \ {starVertex hX₁ hlt j₁, starVertex hX₁ hlt j₂} ⊆ RS := hX_sub
      have hu_pair := eq_or_eq_of_sdiff_pair_sub hKsub huX₁ huS
      have hj₁₂ : j₁ ≠ j₂ := fun h ↦ (zIdx_spec hlt).2.2 (congrArg Fin.val h)
      let b : Fin (G.cliqueNum + 1) := if u = starVertex hX₁ hlt j₁ then j₂ else j₁
      have hub : u ≠ starVertex hX₁ hlt b := by
        dsimp only [b]; split_ifs with hu1
        exacts [hu1 ▸ (starVertex_injective hX₁ hlt).ne hj₁₂,
          (hu_pair.resolve_left hu1) ▸ (starVertex_injective hX₁ hlt).ne hj₁₂.symm]
      have hmem_S : ∀ {w}, w ∈ X₁ → w ≠ u → w ≠ starVertex hX₁ hlt b → w ∈ RS := by
        intro w hwX hwu hwb; refine hKsub (Finset.mem_sdiff.mpr ⟨hwX, ?_⟩)
        dsimp only [b] at hwb; rcases hu_pair with hu1 | hu2
        · simp only [hu1, ↓reduceIte] at hwb; simp [hu1 ▸ hwu, hwb]
        · simp only [show u ≠ starVertex hX₁ hlt j₁ from
            hu2 ▸ (starVertex_injective hX₁ hlt).ne hj₁₂.symm, ↓reduceIte] at hwb
          simp [hwb, hu2 ▸ hwu]
      by_cases hG1 : s₁ = 1
      · have hnadj12 : ¬ G.Adj (starVertex hX₁ hlt j₁) (starVertex hX₁ hlt j₂) := by
          rw [show j₂ = ⟨G.cliqueNum, Nat.lt_succ_self _⟩ from Fin.ext (by simp [j₂, zIdx2, hG1]),
            starVertex_adj_iff, adj_comm, hG1,
            completeSubStar_last_adj_iff (by omega) (by simp [j₁, zIdx1, hG1]; omega)]
          simp [j₁, zIdx1, hG1]
        have hvX₁ : v ∉ X₁ := fun hvX' ↦ by
          rcases hu_pair with rfl | rfl <;>
            rcases eq_or_eq_of_sdiff_pair_sub hKsub hvX' hvS with rfl | rfl
          exacts [hadj.ne rfl, hnadj12 hadj, hnadj12 hadj.symm, hadj.ne rfl]
        have hb_or : b.val = G.cliqueNum - 1 ∨ b.val = G.cliqueNum := by
          dsimp only [b]; split_ifs <;> simp [j₁, j₂, zIdx1, zIdx2, hG1]
        have hX_c : (X₁.erase (starVertex hX₁ hlt b)).card = G.cliqueNum := by
          have hc : X₁.card = G.cliqueNum + 1 := by
            simpa [hlt] using (isStageBlock_of_mem_stageBlocks hX₁).card_eq
          rw [Finset.card_erase_of_mem (starVertex_mem hX₁ hlt b), hc]; omega
        have hC_cl : G.IsClique ((X₁.erase (starVertex hX₁ hlt b) : Finset V) : Set V) := by
          intro x hx y hy hxy; obtain ⟨hx_ne, hxX⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
          obtain ⟨hy_ne, hyX⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hy)
          obtain ⟨kx, rfl⟩ := exists_starVertex_eq hX₁ hlt hxX
          obtain ⟨ky, rfl⟩ := exists_starVertex_eq hX₁ hlt hyX
          have hkx : kx.val ≠ b.val := fun h ↦ hx_ne (congrArg _ (Fin.ext h))
          have hky : ky.val ≠ b.val := fun h ↦ hy_ne (congrArg _ (Fin.ext h))
          have hkxy : kx.val ≠ ky.val := fun h ↦ hxy (congrArg _ (Fin.ext h))
          rw [starVertex_adj_iff, hG1, completeSubStar_adj]
          refine ⟨fun h ↦ hxy (congrArg _ h), fun h ↦ ?_⟩; have := kx.isLt; have := ky.isLt
          rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb_or with _ | _ <;> omega
        obtain ⟨w, hwE, hwu, hadj_wu, hnot_wv⟩ := exists_mem_clique_adj_not_adj hC_cl
          (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hub, huX₁⟩)) hadj
          (claim_I hvX₁ (Finset.erase_subset _ X₁) hX_c)
        obtain ⟨hwb, hwX⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hwE)
        exact ⟨w, Finset.mem_coe.mpr (hmem_S hwX hwu hwb), iff_of_true hadj_wu hnot_wv⟩
      · have hΓ2 : 2 ≤ s₁ := by omega
        have hj_lt : j₁.val < G.cliqueNum ∧ j₂.val < G.cliqueNum := by
          simp only [j₁, j₂, zIdx1, zIdx2, hG1, ↓reduceIte]; omega
        by_cases hvX₁ : v ∈ X₁
        · let apex := starVertex hX₁ hlt ⟨G.cliqueNum, Nat.lt_succ_self _⟩
          have hapex_S : apex ∈ RS := hKsub (Finset.mem_sdiff.mpr ⟨starVertex_mem hX₁ hlt _, by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h ↦ hj_lt.1.ne (congrArg Fin.val (starVertex_injective hX₁ hlt h)).symm,
              fun h ↦ hj_lt.2.ne (congrArg Fin.val (starVertex_injective hX₁ hlt h)).symm⟩⟩)
          have hadj_ap : ∀ j : Fin (G.cliqueNum + 1), j.val < G.cliqueNum →
              (G.Adj apex (starVertex hX₁ hlt j) ↔ j.val < G.cliqueNum - s₁) := fun j hj ↦ by
            rw [starVertex_adj_iff, completeSubStar_last_adj_iff (by omega) hj]
          have hadj_a1 := (hadj_ap j₁ hj_lt.1).mpr (by simp [j₁, zIdx1, hG1]; omega)
          have hnadj_a2 := mt (hadj_ap j₂ hj_lt.2).mp (by simp [j₂, zIdx2, hG1])
          refine ⟨apex, Finset.mem_coe.mpr hapex_S, ?_⟩
          rcases hu_pair with rfl | rfl <;>
            rcases eq_or_eq_of_sdiff_pair_sub hKsub hvX₁ hvS with rfl | rfl
          exacts [(hadj.ne rfl).elim, iff_of_true hadj_a1 hnadj_a2,
            iff_of_false hnadj_a2 (not_not.mpr hadj_a1), (hadj.ne rfl).elim]
        · have hv_rem := remVerts_anti G hs₁_lo hs₁₂ (subset_remVerts_of_mem_stageBlocks hX₂ hvX₂)
          have hu_C : u ∈ starBaseClique hX₁ hlt :=
            hu_pair.elim (fun h ↦ h ▸ (mem_starBaseClique_iff hX₁ hlt).mpr ⟨j₁, hj_lt.1, rfl⟩)
              fun h ↦ h ▸ (mem_starBaseClique_iff hX₁ hlt).mpr ⟨j₂, hj_lt.2, rfl⟩
          have hb_C : starVertex hX₁ hlt b ∈ starBaseClique hX₁ hlt :=
            (mem_starBaseClique_iff hX₁ hlt).mpr
              ⟨b, by dsimp only [b]; split_ifs; exacts [hj_lt.2, hj_lt.1], rfl⟩
          obtain ⟨w, hwE, hwu, hadj_wu, hnot_wv⟩ := exists_mem_clique_adj_not_adj
            ((isClique_starBaseClique hX₁ hlt).subset
              (Finset.coe_subset.mpr (Finset.erase_subset (starVertex hX₁ hlt b) _)))
            (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hub, hu_C⟩)) hadj
            (by rw [Finset.coe_erase]; exact claim_II_general hΓ2 hlt hX₁ hb_C hv_rem hvX₁)
          obtain ⟨hwb, hwC⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hwE)
          exact ⟨w, Finset.mem_coe.mpr (hmem_S (starBaseClique_subset hX₁ hlt hwC) hwu hwb),
            iff_of_true hadj_wu hnot_wv⟩
    · let l₁ := (exists_avoidIdx hω hlt hX₁ hτ_adj hle).choose
      obtain rfl := eq_of_erase_sub hX_sub huX₁ huS
      have hvX₁ : v ∉ X₁ := fun hv ↦ hadj.ne (eq_of_erase_sub hX_sub hv hvS).symm
      obtain ⟨w, hwC, hwu, hadj_wu, hnot_wv⟩ := exists_mem_clique_adj_not_adj
        (isClique_starBaseClique hX₁ hlt) (Finset.mem_coe.mpr ((mem_starBaseClique_iff hX₁ hlt).mpr
          ⟨l₁, (exists_avoidIdx hω hlt hX₁ hτ_adj hle).choose_spec.1, rfl⟩)) hadj
        (claim_I hvX₁ (starBaseClique_subset hX₁ hlt) (card_starBaseClique hX₁ hlt))
      exact ⟨w, Finset.mem_coe.mpr (hX_sub (Finset.mem_erase.mpr
        ⟨hwu, starBaseClique_subset hX₁ hlt (Finset.mem_coe.mp hwC)⟩)),
        iff_of_true hadj_wu hnot_wv⟩
    · exact (huS (Finset.mem_coe.mpr (hX_sub huX₁))).elim
  · by_cases heq_ω : s₁ = G.cliqueNum
    · subst heq_ω; have hvX₁ : v ∈ X₁ := of_not_not fun hv_not ↦ claim_IV_remVerts (by omega) hX₁
        huX₁ (remVerts_anti G (by omega) hs₁₂ (subset_remVerts_of_mem_stageBlocks hX₂ hvX₂))
        hv_not hadj
      rcases mem_union_or_snd_runStarSteps (ps := starStagePairs G) hX₁ with ⟨e, he, hX₁_e⟩ | hsnd
      · obtain ⟨hp_mem, hτ_sub, hτ_adj⟩ := mem_fst_runStarSteps he
        obtain ⟨⟨hΓ1, hΓ⟩, hX⟩ := mem_starStagePairs_iff.mp hp_mem
        have hG_sub := star_sub he hΓ1 hΓ hX hτ_sub hτ_adj
        let cp := starCliquePair hΓ1 hΓ hX (hτ_sub hX₁_e) (hτ_adj X₁ hX₁_e)
        have hY_sub : X₁ \ {cp.1.1, cp.1.2} ⊆ RS := fun z hz ↦ hG_sub (Finset.mem_union.mpr
          (Or.inr (Finset.mem_biUnion.mpr ⟨⟨X₁, hX₁_e⟩, Finset.mem_attach _ _, hz⟩)))
        obtain ⟨_, _, _, hadj_p1, hnadj_p2, _⟩ := cp.2
        have hw_mem : starVertex hX hΓ (exists_starVertex_adj_of_edge hX hΓ
            (hτ_adj X₁ hX₁_e)).choose ∈ starGroupSet hω hΓ1 hΓ hX hτ_sub hτ_adj := by
          refine Finset.mem_union.mpr (Or.inl ?_); simp only [starGroupXPart]
          split_ifs with h0 hle
          · exact (Finset.notMem_empty X₁ (Finset.card_eq_zero.mp h0 ▸ hX₁_e)).elim
          · exact Finset.mem_erase.mpr ⟨(starVertex_injective hX hΓ).ne
              ((exists_avoidIdx hω hΓ hX hτ_adj hle).choose_spec.2 X₁ hX₁_e).symm,
              starVertex_mem hX hΓ _⟩
          · exact starVertex_mem hX hΓ _
        refine ⟨_, Finset.mem_coe.mpr (hG_sub hw_mem), ?_⟩
        rcases eq_or_eq_of_sdiff_pair_sub hY_sub huX₁ huS with rfl | rfl <;>
          rcases eq_or_eq_of_sdiff_pair_sub hY_sub hvX₁ hvS with rfl | rfl
        exacts [(hadj.ne rfl).elim, iff_of_true hadj_p1 hnadj_p2,
          iff_of_false hnadj_p2 (not_not.mpr hadj_p1), (hadj.ne rfl).elim]
      · rw [starSteps_final_empty (by omega) hconn hn] at hsnd; simp at hsnd
    · by_cases hs_le : s₁ ≤ 2 * G.cliqueNum - 2
      · have hneX₁ : X₁.Nonempty := ⟨u, huX₁⟩
        have hsub : X₁.erase hneX₁.choose ⊆ RS := fun z hz ↦ by
          simp only [RS, constructedResolvingSet, hω, ↓reduceDIte, Finset.mem_union,
            upperCliqueSet]
          exact Or.inr (Finset.mem_biUnion.mpr ⟨s₁, Finset.mem_Icc.mpr ⟨by omega, hs_le⟩,
            Finset.mem_biUnion.mpr ⟨X₁, hX₁, by simpa [upperCliqueBlockSet, hneX₁] using hz⟩⟩)
        obtain rfl := eq_of_erase_sub hsub huX₁ huS
        have hX₁₂ : X₁ ≠ X₂ := fun h ↦ hadj.ne (eq_of_erase_sub hsub (h ▸ hvX₂) hvS).symm
        obtain ⟨-, hX₁_cl⟩ := (isStageBlock_of_ge (by omega)).mp
          (isStageBlock_of_mem_stageBlocks hX₁)
        obtain ⟨w, hwX₁, hwu, hadj_wu, hnot_wv⟩ := exists_mem_clique_adj_not_adj hX₁_cl
          (Finset.mem_coe.mpr huX₁) hadj
          (claim_III (by omega) hs₁₂ (Finset.mem_Icc.mp hs₂).2 hX₁ hX₂ hX₁₂ hvX₂)
        exact ⟨w, Finset.mem_coe.mpr (hsub (Finset.mem_erase.mpr ⟨hwu, Finset.mem_coe.mp hwX₁⟩)),
          iff_of_true hadj_wu hnot_wv⟩
      · obtain rfl : s₁ = 2 * G.cliqueNum - 1 := by omega
        obtain rfl : s₂ = 2 * G.cliqueNum - 1 := by have := (Finset.mem_Icc.mp hs₂).2; omega
        exact (not_adj_of_mem_remVerts_last (by omega)
          (subset_remVerts_of_mem_stageBlocks hX₁ huX₁)
          (subset_remVerts_of_mem_stageBlocks hX₂ hvX₂) hadj).elim
/-- **Main Resolving Set Theorem (`ω ≥ 4`)** (line 352): `constructedResolvingSet G` resolves. -/
theorem isLocalAdjMetricGenerator_constructedResolvingSet {G : SimpleGraph V}
    (hconn : G.Connected) (hω : 4 ≤ G.cliqueNum) (hn : G.cliqueNum + 1 ≤ Fintype.card V) :
    G.IsLocalAdjMetricGenerator (constructedResolvingSet G : Set V) := by
  classical
  intro u v huS hvS hadj; have hpart := biUnion_stageVerts_eq_univ (G := G) (by omega)
  obtain ⟨s₁, hs₁, hu_st⟩ := Finset.mem_biUnion.mp (hpart.symm ▸ Finset.mem_univ u)
  obtain ⟨s₂, hs₂, hv_st⟩ := Finset.mem_biUnion.mp (hpart.symm ▸ Finset.mem_univ v)
  obtain ⟨X₁, hX₁, huX₁⟩ := mem_stageVerts_iff.mp hu_st
  obtain ⟨X₂, hX₂, hvX₂⟩ := mem_stageVerts_iff.mp hv_st
  rcases le_total s₁ s₂ with hs₁₂ | hs₂₁
  · exact resolve_ordered_stages hconn hω hn hs₁ hs₂ hs₁₂ hX₁ hX₂ huX₁ hvX₂ huS hvS hadj
  · exact (resolve_ordered_stages hconn hω hn hs₂ hs₁ hs₂₁ hX₂ hX₁ hvX₂ huX₁ hvS huS hadj.symm).imp
      fun _ ⟨hwS, hiff⟩ ↦ ⟨hwS, by tauto⟩
/-- **Cross-Multiplied Bound (`ω ≥ 4`)** (line 354): `(ω - 1) * |S| ≤ (ω - 2) * n(G)`. -/
theorem card_constructedResolvingSet_mul_le {G : SimpleGraph V} (hconn : G.Connected)
    (hω : 4 ≤ G.cliqueNum) (hn : G.cliqueNum + 1 ≤ Fintype.card V) :
    (G.cliqueNum - 1) * (constructedResolvingSet G).card ≤ (G.cliqueNum - 2) * Fintype.card V := by
  classical
  let steps := (runStarSteps G (starStagePairs G) (stageBlocks G G.cliqueNum)).1
  let f : {e // e ∈ steps} → Finset V := fun ⟨_, he⟩ ↦
    let hm := mem_fst_runStarSteps he; let hp := mem_starStagePairs_iff.mp hm.1
    starGroupSet hω hp.1.1 hp.1.2 hp.2 hm.2.1 hm.2.2
  have hstar_le : (G.cliqueNum - 1) * (steps.attach.foldr (fun u acc ↦ f u ∪ acc) ∅).card ≤
      (G.cliqueNum - 2) * (steps.map fun e ↦ G.cliqueNum * (e.2.card + 1) + 1).sum := by
    conv_rhs => rw [← steps.attach_map_subtype_val, List.map_map]
    exact mul_card_foldr_union_le f (fun u ↦ G.cliqueNum * (u.1.2.card + 1) + 1) steps.attach
      fun ⟨_, he⟩ _ ↦ mul_card_starGroupSet_le hω _ _ _ _ _
  have hlen : steps.length = (starStagePairs G).length := by
    simpa [steps] using congrArg List.length (map_fst_runStarSteps G _ (stageBlocks G G.cliqueNum))
  have hsum_tau : (steps.map fun e ↦ e.2.card).sum = (stageBlocks G G.cliqueNum).card := by
    have h := sum_card_runStarSteps G (starStagePairs G) (stageBlocks G G.cliqueNum)
    rwa [starSteps_final_empty (by omega) hconn hn, Finset.card_empty, Nat.add_zero] at h
  have hcard_sv : ∀ s, (stageVerts G s).card = ∑ X ∈ stageBlocks G s, X.card := fun s ↦ by
    rw [stageVerts_def, Finset.card_biUnion (pairwiseDisjoint_stageBlocks G s)]; rfl
  have hstar_verts : (steps.map fun e ↦ G.cliqueNum * (e.2.card + 1) + 1).sum =
      (∑ s ∈ Finset.Icc 1 (G.cliqueNum - 1), (stageVerts G s).card) +
        (stageVerts G G.cliqueNum).card := by
    rw [sum_star_weights_eq, hlen, length_starStagePairs G (by omega), hsum_tau]; congr 1
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : s < G.cliqueNum := by have := (Finset.mem_Icc.mp hs).2; omega
      rw [hcard_sv, Finset.sum_congr rfl fun X hX ↦ by
        simpa [hs_lt] using (isStageBlock_of_mem_stageBlocks hX).card_eq,
        Finset.sum_const, smul_eq_mul]
    · rw [hcard_sv, Finset.sum_congr rfl fun Y hY ↦
        ((isStageBlock_of_ge le_rfl).mp (isStageBlock_of_mem_stageBlocks hY)).1,
        Finset.sum_const, smul_eq_mul]; congr 1; omega
  have hupper_le : (G.cliqueNum - 1) * (upperCliqueSet G).card ≤ (G.cliqueNum - 2) *
      ∑ s ∈ Finset.Icc (G.cliqueNum + 1) (2 * G.cliqueNum - 2), (stageVerts G s).card := by
    refine (Nat.mul_le_mul_left _ (by
      simp only [upperCliqueSet]; exact Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
    obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Icc.mp hs; rw [hcard_sv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun X hX ↦ ?_
    have hblk := isStageBlock_of_mem_stageBlocks hX
    have hne := hblk.nonempty (by omega) (by omega)
    have hX_c : X.card = 2 * G.cliqueNum - s := by
      simpa [show ¬ s < G.cliqueNum by omega] using hblk.card_eq
    simp only [upperCliqueBlockSet, hne, ↓reduceDIte, Finset.card_erase_of_mem hne.choose_spec]
    exact cliqueNum_sub_one_mul_pred_le (by omega) (by omega)
  have hverts_le : (∑ s ∈ Finset.Icc 1 (G.cliqueNum - 1), (stageVerts G s).card) +
      (stageVerts G G.cliqueNum).card +
      (∑ s ∈ Finset.Icc (G.cliqueNum + 1) (2 * G.cliqueNum - 2), (stageVerts G s).card) ≤
      Fintype.card V := by
    have huniv : Fintype.card V =
        ∑ s ∈ Finset.Icc 1 (2 * G.cliqueNum - 1), (stageVerts G s).card := by
      rw [← Finset.card_biUnion (pairwiseDisjoint_stageVerts G),
        biUnion_stageVerts_eq_univ (by omega), Finset.card_univ]
    have hdisj : Disjoint (Finset.Icc 1 (G.cliqueNum - 1))
        (Finset.Icc (G.cliqueNum + 1) (2 * G.cliqueNum - 2)) :=
      Finset.disjoint_left.mpr fun s h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    have hsub : Finset.Icc 1 (2 * G.cliqueNum - 2) ⊆ Finset.Icc 1 (2 * G.cliqueNum - 1) :=
      Finset.Icc_subset_Icc_right (by omega)
    have hle := Finset.sum_le_sum_of_subset (f := fun s ↦ (stageVerts G s).card) hsub
    rw [← huniv, show Finset.Icc 1 (2 * G.cliqueNum - 2) = insert G.cliqueNum
          (Finset.Icc 1 (G.cliqueNum - 1) ∪ Finset.Icc (G.cliqueNum + 1) (2 * G.cliqueNum - 2)) by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega,
      Finset.sum_insert (by simp; omega), Finset.sum_union hdisj] at hle; omega
  rw [hstar_verts] at hstar_le; simp only [constructedResolvingSet, hω, ↓reduceDIte]
  refine (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans ?_
  rw [Nat.mul_add]; refine (Nat.add_le_add hstar_le hupper_le).trans ?_
  rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hverts_le
/-- **Real Cardinality Bound (`ω ≥ 4`)** (line 354): `(|S| : ℝ) ≤ ((ω - 2)/(ω - 1)) * n(G)`. -/
theorem card_constructedResolvingSet_le_real {G : SimpleGraph V} (hconn : G.Connected)
    (hω : 4 ≤ G.cliqueNum) (hn : G.cliqueNum + 1 ≤ Fintype.card V) :
    ((constructedResolvingSet G).card : ℝ) ≤
      ((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1) * (Fintype.card V : ℝ) := by
  have hcast : (((G.cliqueNum - 1) * (constructedResolvingSet G).card : ℕ) : ℝ) ≤
      (((G.cliqueNum - 2) * Fintype.card V : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_constructedResolvingSet_mul_le hconn hω hn)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
  simp only [Nat.cast_one, Nat.cast_ofNat] at hcast
  have hw4 : (4 : ℝ) ≤ (G.cliqueNum : ℝ) := by exact_mod_cast hω
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
/-- Packaging of the Section 2 resolving set construction (`4 ≤ G.cliqueNum`). -/
theorem exists_finset_isLocalAdjMetricGenerator_of_four_le_cliqueNum {G : SimpleGraph V}
    (hconn : G.Connected) (hω : 4 ≤ G.cliqueNum) (hn : G.cliqueNum + 1 ≤ Fintype.card V) :
    ∃ S : Finset V, G.IsLocalAdjMetricGenerator (S : Set V) ∧
      (G.cliqueNum - 1) * S.card ≤ (G.cliqueNum - 2) * Fintype.card V ∧
      (S.card : ℝ) ≤ ((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1) * (Fintype.card V : ℝ) :=
  ⟨constructedResolvingSet G, isLocalAdjMetricGenerator_constructedResolvingSet hconn hω hn,
    card_constructedResolvingSet_mul_le hconn hω hn,
    card_constructedResolvingSet_le_real hconn hω hn⟩
end FiniteGraphProcesses
end Papers.arxiv_2507_13777
