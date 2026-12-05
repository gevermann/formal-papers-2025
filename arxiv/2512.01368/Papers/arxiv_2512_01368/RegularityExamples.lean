module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Thomsen, "On the future cover of a
   sofic shift", arXiv:2512.01368, https://arxiv.org/abs/2512.01368v4. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01368.Regularity

/-!
# Regularity Examples and Counterexamples (§2.2)

Concrete finite labeled graphs and counterexamples from §2.2 of Klaus Thomsen,
*On the future cover of a sofic shift* (`arXiv:2512.01368`), under standard Lean axioms.

## Main declarations

* `exNonRegularGraph` (Example `\label{03-10-25}` / Fig. `\label{04-09-25gxx}`),
  `exNonRegularGraph_witness_mem_rayFollowerSet`, and `not_isRegularVertex_exNonRegularGraph_zero`:
  right-resolving and follower-separated, but vertex `0` (`a`) is not regular.
* `evenZeroShiftGraph` & `evenZeroShiftEquiv`: minimal right-resolving presentation of the even
  shift under Thomsen's `0`-even convention, conjugate to `evenShiftGraph`.
* `evenNonSyncGraph` (Remark `\label{26-09-25x}` / Fig. `\label{26-09-25}`): strongly connected,
  right-resolving, regular presentation of the even shift with no magic word.
* `counterexNonRRGraph` & `lemma_12_09_25b_counterexample`: sharpness counterexample showing
  `IsRightResolving` cannot be dropped in `lemma_12_09_25b` (Lemma `\label{12-09-25b}`).
* `evenFutureGraph` & `evenFutureGraph_periodTwo_not_mem_regularRays` (Example `\label{03-10-25a}`
  / Fig. `\label{11-09-25cx}`): regular graph whose period-`2` rays are not regular.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01368

open Function Set SymbolicDynamics.FullShift

section ExamplesAndCounterexamples

private theorem not_mem_vFS {V E A : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {G : LabeledGraph V E A} {v : V} {a : A} (h : ∀ e : E, G.src e = v → G.label e ≠ a)
    {w : ℕ → A} (hw : w 0 = a) : w ∉ G.vertexFollowerSet v := fun hm ↦ by
  obtain ⟨γ, _, hs, hl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hm
  exact h (γ 0) hs ((congrFun hl 0).trans hw)

private theorem mod2_mem_edgeShift {V E A : Type*} [TopologicalSpace E] [DiscreteTopology E]
    {G : LabeledGraph V E A} {a b : E} (hab : G.tgt a = G.src b) (hba : G.tgt b = G.src a) :
    (fun n : ℤ ↦ if n % 2 = 0 then a else b) ∈ G.edgeShift := by
  rw [LabeledGraph.mem_edgeShift_iff]; intro n
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hn | hn <;>
    simp [hn, show (n + 1) % 2 = (n % 2 + 1) % 2 by omega, hab, hba]

private theorem piecewise_ray_mem_edgeShift {V E A : Type*} [TopologicalSpace E]
    [DiscreteTopology E] {G : LabeledGraph V E A} (a b c : E) (haa : G.tgt a = G.src a)
    (hab : G.tgt a = G.src b) (hbc : G.tgt b = G.src c) (hcc : G.tgt c = G.src c) :
    (fun i : ℤ ↦ if i ≤ -1 then a else if i = 0 then b else c) ∈ G.edgeShift := by
  rw [LabeledGraph.mem_edgeShift_iff]; intro i
  split_ifs <;> first | exact haa | exact hab | exact hbc | exact hcc | omega

private theorem int_period_two {α : Type*} {x : ℤ → α} (h2 : ∀ n : ℤ, x (n + 2) = x n)
    (n : ℤ) : x n = if n % 2 = 0 then x 0 else x 1 := by
  have hs : ∀ k : ℤ, x (n % 2 + 2 * k) = x (n % 2) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih => rw [show n % 2 + 2 * ((m : ℤ) + 1) = n % 2 + 2 * m + 2 by ring, h2, ih]
    | pred m ih => rw [← ih, ← h2 (n % 2 + 2 * (-(m : ℤ) - 1))]; congr 1; ring
  have hd := hs (n / 2); rw [Int.emod_add_mul_ediv] at hd
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hm | hm <;> simp_all

/-- Example `\label{03-10-25}` / Fig. `\label{04-09-25gxx}`: `3`-vertex, `6`-edge labeled graph
over alphabet `Fin 4` (`0,1,2,3` for `1,2,3,4`). -/
def exNonRegularGraph : LabeledGraph (Fin 3) (Fin 6) (Fin 4) where
  src := fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 2
  tgt := fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 1
  label := fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 3 | 5 => 2
theorem exNonRegularGraph_def : exNonRegularGraph =
    ⟨fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 2,
     fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 1,
     fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 3 | 5 => 2⟩ := by rfl
@[simp, grind =] theorem exNonRegularGraph_src (e : Fin 6) : exNonRegularGraph.src e =
    match e with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 2 := by rfl
@[simp, grind =] theorem exNonRegularGraph_tgt (e : Fin 6) : exNonRegularGraph.tgt e =
    match e with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 1 := by rfl
@[simp, grind =] theorem exNonRegularGraph_label (e : Fin 6) : exNonRegularGraph.label e =
    match e with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 3 | 5 => 2 := by rfl
theorem exNonRegularGraph_isEssential : exNonRegularGraph.IsEssential :=
  LabeledGraph.isEssential_iff.mpr
    ⟨LabeledGraph.hasNoSinks_iff.mpr fun v ↦
       ⟨if v = 0 then 0 else if v = 1 then 2 else 3, by fin_cases v <;> rfl⟩,
     LabeledGraph.hasNoSources_iff.mpr fun v ↦
       ⟨if v = 0 then 0 else if v = 1 then 1 else 3, by fin_cases v <;> rfl⟩⟩
theorem exNonRegularGraph_isRightResolving : exNonRegularGraph.IsRightResolving :=
  LabeledGraph.isRightResolving_iff.mpr fun e₁ e₂ hs hl ↦ by
    fin_cases e₁ <;> fin_cases e₂ <;> simp at hs hl ⊢
theorem exNonRegularGraph_isFollowerSeparated : exNonRegularGraph.IsFollowerSeparated := by
  let r01 : ℕ → Fin 4 := fun n ↦ if n = 0 then 1 else 0
  have hr01 : r01 ∈ exNonRegularGraph.vertexFollowerSet 0 :=
    LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨fun n ↦ if n = 0 then 1 else 2,
      LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by cases n <;> simp, rfl,
      funext fun n ↦ by cases n <;> simp [r01]⟩
  have hn12 : ∀ v : Fin 3, v ≠ 0 → r01 ∉ exNonRegularGraph.vertexFollowerSet v := fun v hv ↦
    not_mem_vFS (a := 1) (fun e hs hl ↦ by fin_cases v <;> fin_cases e <;> simp at hv hs hl) rfl
  have hn3 : (fun _ : ℕ ↦ (3 : Fin 4)) ∉ exNonRegularGraph.vertexFollowerSet 1 :=
    not_mem_vFS (a := 3) (fun e hs hl ↦ by fin_cases e <;> simp at hs hl) rfl
  rw [LabeledGraph.isFollowerSeparated_iff]; intro u v huv
  fin_cases u <;> fin_cases v <;> first
    | rfl | exact False.elim (hn12 _ (by decide) (huv ▸ hr01))
    | exact False.elim (hn3 (huv ▸ LabeledGraph.mem_vertexFollowerSet_iff.mpr
        ⟨fun _ ↦ 4, LabeledGraph.mem_oneSidedShift_iff.mpr fun _ ↦ rfl, rfl, rfl⟩))
/-- Witness for Example `\label{03-10-25}`: for any `z ∈ exNonRegularGraph.edgeShift` with
`exNonRegularGraph.tgt (z (-1)) = 0`, the right-infinite sequence `2, 0, 0, …` (`31^\infty` in
`1`-based labels) lies in `F(L(z)) \ f(0)`. -/
theorem exNonRegularGraph_witness_mem_rayFollowerSet {z : ℤ → Fin 6}
    (hz : z ∈ exNonRegularGraph.edgeShift) (hztgt : exNonRegularGraph.tgt (z (-1)) = 0) :
    (fun n : ℕ ↦ if n = 0 then (2 : Fin 4) else 0) ∈
        rayFollowerSet (exNonRegularGraph.presentedShift : Set (ℤ → Fin 4))
          (oneBlockCode exNonRegularGraph.label z) ∧
      (fun n : ℕ ↦ if n = 0 then (2 : Fin 4) else 0) ∉
        exNonRegularGraph.vertexFollowerSet 0 := by
  have ht0 : ∀ e : Fin 6, exNonRegularGraph.tgt e = 0 → e = 0 := fun e h ↦ by
    fin_cases e <;> simp at h ⊢
  have hneg : ∀ k : ℕ, z (-1 - (k : ℤ)) = 0 := fun k ↦ by
    induction k with
    | zero => exact ht0 _ (by simpa using hztgt)
    | succ k ih =>
      have hs := LabeledGraph.mem_edgeShift_iff.mp hz (-1 - ((k + 1 : ℕ) : ℤ))
      rw [show -1 - ((k + 1 : ℕ) : ℤ) + 1 = -1 - (k : ℤ) by omega, ih] at hs
      exact ht0 _ hs
  let x' : ℤ → Fin 6 := fun i ↦ if i ≤ -1 then 3 else if i = 0 then 5 else 2
  refine ⟨mem_rayFollowerSet_iff.mpr ⟨oneBlockCode exNonRegularGraph.label x',
    LabeledGraph.mem_presentedShift_iff.mpr
      ⟨x', piecewise_ray_mem_edgeShift 3 5 2 rfl rfl rfl rfl, rfl⟩,
    fun i hi ↦ by
      rw [oneBlockCode_apply, oneBlockCode_apply, show x' i = 3 from by simp [x', hi],
        show i = -1 - ((-1 - i).toNat : ℤ) by omega, hneg (-1 - i).toNat]; rfl,
    fun n ↦ by
      cases n with
      | zero => simp [x', oneBlockCode_apply]
      | succ m =>
        simp [x', oneBlockCode_apply, show ¬ ((m : ℤ) + 1 ≤ -1) by omega,
          show (m : ℤ) + 1 ≠ 0 by omega]⟩,
    not_mem_vFS (a := 2) (fun e hs hl ↦ by fin_cases e <;> simp at hs hl) rfl⟩

theorem not_isRegularVertex_exNonRegularGraph_zero : ¬ IsRegularVertex exNonRegularGraph 0 := by
  intro hreg; obtain ⟨z, hz, hztgt, hzeq⟩ := isRegularVertex_iff.mp hreg
  obtain ⟨hmem, hnot⟩ := exNonRegularGraph_witness_mem_rayFollowerSet hz hztgt
  exact hnot (hzeq ▸ hmem)
theorem not_exNonRegularGraph_isRegularGraph : ¬ IsRegularGraph exNonRegularGraph := fun h ↦
  not_isRegularVertex_exNonRegularGraph_zero (isRegularGraph_iff.mp h 0)

/-- Minimal right-resolving (`2`-vertex, `3`-edge) graph presenting the even shift under
Thomsen's `0`-even convention, conjugate to `evenShiftGraph` via `Bool.not`. -/
def evenZeroShiftGraph : LabeledGraph Bool (Fin 3) Bool where
  src := evenShiftGraph.src; tgt := evenShiftGraph.tgt; label e := !(evenShiftGraph.label e)
theorem evenZeroShiftGraph_def : evenZeroShiftGraph =
    ⟨evenShiftGraph.src, evenShiftGraph.tgt, fun e ↦ !(evenShiftGraph.label e)⟩ := by rfl
@[simp, grind =] theorem evenZeroShiftGraph_src (e : Fin 3) :
    evenZeroShiftGraph.src e = evenShiftGraph.src e := by rfl
@[simp, grind =] theorem evenZeroShiftGraph_tgt (e : Fin 3) :
    evenZeroShiftGraph.tgt e = evenShiftGraph.tgt e := by rfl
@[simp, grind =] theorem evenZeroShiftGraph_label (e : Fin 3) :
    evenZeroShiftGraph.label e = !(evenShiftGraph.label e) := by rfl
theorem evenZeroShiftGraph_isStronglyConnected : evenZeroShiftGraph.IsStronglyConnected := by
  refine LabeledGraph.isStronglyConnected_iff.mpr ⟨⟨false⟩, fun u v ↦ ?_⟩
  have p := fun e : Fin 3 ↦ LabeledGraph.HasPosPath.of_edge (G := evenZeroShiftGraph) e
  simp only [evenZeroShiftGraph_src, evenZeroShiftGraph_tgt,
    evenShiftGraph_src, evenShiftGraph_tgt] at p
  cases u <;> cases v <;> first | exact p 0 | exact p 1 | exact p 2 | exact (p 2).trans (p 1)
theorem evenZeroShiftGraph_isEssential : evenZeroShiftGraph.IsEssential :=
  evenZeroShiftGraph_isStronglyConnected.isEssential
theorem evenZeroShiftGraph_isRightResolving : evenZeroShiftGraph.IsRightResolving :=
  LabeledGraph.isRightResolving_iff.mpr fun e₁ e₂ hs hl ↦
    (LabeledGraph.isRightResolving_iff.mp evenShiftGraph_isRightResolving) e₁ e₂
      (by simpa using hs) (Bool.not_inj (by simpa using hl))
theorem evenZeroShiftGraph_isFollowerSeparated : evenZeroShiftGraph.IsFollowerSeparated := by
  rw [LabeledGraph.isFollowerSeparated_iff]; intro b₁ b₂ heq
  have htrue : (fun _ : ℕ ↦ true) ∈ evenZeroShiftGraph.vertexFollowerSet false :=
    LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨fun _ ↦ 0,
      LabeledGraph.mem_oneSidedShift_iff.mpr fun _ ↦ by simp, by simp, funext fun _ ↦ by simp⟩
  cases b₁ <;> cases b₂ <;> first | rfl | exact False.elim (not_mem_vFS (a := true)
    (fun e hs hl ↦ by fin_cases e <;> simp at hs hl) rfl (heq ▸ htrue))
theorem evenZeroShiftGraph_isMinimalRightResolvingPresentation :
    IsMinimalRightResolvingPresentation evenZeroShiftGraph evenZeroShiftGraph.presentedShift :=
  isMinimalRightResolvingPresentation_iff.mpr
    ⟨evenZeroShiftGraph_isStronglyConnected, evenZeroShiftGraph_isRightResolving,
      evenZeroShiftGraph_isFollowerSeparated, rfl⟩
/-- `evenZeroShiftGraph.presentedShift` consists of bit-flips of
`evenShiftGraph.presentedShift`. -/
theorem mem_evenZeroShiftGraph_presentedShift_iff {y : ℤ → Bool} :
    y ∈ evenZeroShiftGraph.presentedShift ↔
      oneBlockCode Bool.not y ∈ evenShiftGraph.presentedShift := by
  have heq : evenZeroShiftGraph.edgeShift = evenShiftGraph.edgeShift := by
    ext x; simp [LabeledGraph.mem_edgeShift_iff]
  simp only [LabeledGraph.mem_presentedShift_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, heq ▸ hx, funext fun i ↦ ?_⟩, fun ⟨x, hx, hxy⟩ ↦
    ⟨x, heq ▸ hx, funext fun i ↦ ?_⟩⟩
  · simpa [oneBlockCode_apply] using congrArg Bool.not (congrFun hxy i)
  · simpa [oneBlockCode_apply] using congrArg Bool.not (congrFun hxy i)
/-- Bit-flip conjugacy between `evenZeroShiftGraph.presentedShift` and
`evenShiftGraph.presentedShift`. -/
def evenZeroShiftEquiv :
    SubshiftEquiv evenZeroShiftGraph.presentedShift evenShiftGraph.presentedShift :=
  SubshiftEquiv.ofEquiv
    ⟨fun y ↦ ⟨oneBlockCode Bool.not y.1, mem_evenZeroShiftGraph_presentedShift_iff.mp y.2⟩,
      fun y ↦ ⟨oneBlockCode Bool.not y.1, mem_evenZeroShiftGraph_presentedShift_iff.mpr
        (by convert y.2 using 1; ext i; simp [oneBlockCode_apply])⟩,
      fun _ ↦ Subtype.ext (funext fun _ ↦ Bool.not_not _),
      fun _ ↦ Subtype.ext (funext fun _ ↦ Bool.not_not _)⟩
    (((continuous_oneBlockCode_of_discrete Bool.not).comp continuous_subtype_val).subtype_mk _)
    (((continuous_oneBlockCode_of_discrete Bool.not).comp continuous_subtype_val).subtype_mk _)
    (fun k y ↦ Subtype.ext (oneBlockCode_shift Bool.not k y.1).symm)
theorem evenZeroShiftEquiv_def :
    (evenZeroShiftEquiv : evenZeroShiftGraph.presentedShift → evenShiftGraph.presentedShift) =
      fun y ↦ ⟨oneBlockCode Bool.not y.1,
        mem_evenZeroShiftGraph_presentedShift_iff.mp y.2⟩ := by rfl
@[simp, grind =] theorem coe_evenZeroShiftEquiv (y : evenZeroShiftGraph.presentedShift) :
    (evenZeroShiftEquiv y).1 = oneBlockCode Bool.not y.1 := by rfl
@[simp, grind =] theorem coe_evenZeroShiftEquiv_symm (y : evenShiftGraph.presentedShift) :
    (evenZeroShiftEquiv.symm y).1 = oneBlockCode Bool.not y.1 := by rfl

/-- Remark `\label{26-09-25x}` / Fig. `\label{26-09-25}`: strongly connected, right-resolving,
regular presentation of the even shift with no magic word. -/
def evenNonSyncGraph : LabeledGraph (Fin 4) (Fin 6) Bool where
  src := fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3
  tgt := fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 2
  label := fun | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false
theorem evenNonSyncGraph_def : evenNonSyncGraph =
    ⟨fun | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3,
     fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 2,
     fun | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false⟩ := by rfl
@[simp, grind =] theorem evenNonSyncGraph_src (e : Fin 6) : evenNonSyncGraph.src e =
    match e with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3 := by rfl
@[simp, grind =] theorem evenNonSyncGraph_tgt (e : Fin 6) : evenNonSyncGraph.tgt e =
    match e with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 2 := by rfl
@[simp, grind =] theorem evenNonSyncGraph_label (e : Fin 6) : evenNonSyncGraph.label e =
    match e with
    | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false := by rfl
theorem evenNonSyncGraph_isStronglyConnected : evenNonSyncGraph.IsStronglyConnected := by
  refine LabeledGraph.isStronglyConnected_iff.mpr ⟨⟨0⟩, fun u v ↦ ?_⟩
  have p := fun e : Fin 6 ↦ LabeledGraph.HasPosPath.of_edge (G := evenNonSyncGraph) e
  simp only [evenNonSyncGraph_src, evenNonSyncGraph_tgt] at p
  fin_cases u <;> fin_cases v <;> first
    | exact p 0 | exact p 1 | exact p 2 | exact p 3 | exact p 4 | exact p 5
    | exact (p 0).trans (p 1) | exact (p 1).trans (p 0) | exact (p 3).trans (p 2)
    | exact (p 5).trans (p 4) | exact (p 0).trans (p 2) | exact (p 2).trans (p 4)
    | exact (p 3).trans (p 1) | exact (p 5).trans (p 3)
    | exact ((p 0).trans (p 2)).trans (p 4) | exact ((p 5).trans (p 3)).trans (p 1)
theorem evenNonSyncGraph_isEssential : evenNonSyncGraph.IsEssential :=
  evenNonSyncGraph_isStronglyConnected.isEssential
theorem evenNonSyncGraph_isRightResolving : evenNonSyncGraph.IsRightResolving :=
  LabeledGraph.isRightResolving_iff.mpr fun e₁ e₂ hs hl ↦ by
    fin_cases e₁ <;> fin_cases e₂ <;> simp at hs hl ⊢
private def evenNonSyncToZeroHom : LabeledGraphHom evenNonSyncGraph evenZeroShiftGraph where
  vertMap := fun | 0 => true | 1 => false | 2 => false | 3 => true
  edgeMap := fun | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 1 | 5 => 2
  map_src e := by fin_cases e <;> simp
  map_tgt e := by fin_cases e <;> simp
  map_label e := by fin_cases e <;> simp
private def evenNonSyncLiftEdge : Fin 4 → Fin 3 → Fin 6
  | 0, _ => 0 | 1, 0 => 2 | 1, _ => 1 | 2, 0 => 3 | 2, _ => 4 | 3, _ => 5
private theorem evenNonSyncLiftEdge_spec (u : Fin 4) (e : Fin 3)
    (h : evenNonSyncToZeroHom.vertMap u = evenZeroShiftGraph.src e) :
    evenNonSyncGraph.src (evenNonSyncLiftEdge u e) = u ∧
      evenNonSyncToZeroHom.edgeMap (evenNonSyncLiftEdge u e) = e := by
  fin_cases u <;> fin_cases e <;> simp_all [evenNonSyncToZeroHom, evenNonSyncLiftEdge]
private def evenNonSyncSymm : LabeledGraphEquiv evenNonSyncGraph evenNonSyncGraph where
  vertEquiv := ⟨(3 - ·), (3 - ·),
    fun v ↦ by fin_cases v <;> rfl, fun v ↦ by fin_cases v <;> rfl⟩
  edgeEquiv := ⟨(5 - ·), (5 - ·),
    fun e ↦ by fin_cases e <;> rfl, fun e ↦ by fin_cases e <;> rfl⟩
  map_src e := by fin_cases e <;> rfl
  map_tgt e := by fin_cases e <;> rfl
  map_label e := by fin_cases e <;> rfl
theorem evenNonSyncGraph_presentedShift_eq :
    evenNonSyncGraph.presentedShift = evenZeroShiftGraph.presentedShift := by
  refine le_antisymm evenNonSyncToZeroHom.presentedShift_le
    (Subshift.le_iff_biLanguage_subset.mpr fun u hu ↦ ?_)
  rcases eq_or_ne u [] with rfl | hu_ne
  · exact nil_mem_biLanguage_iff.mpr ⟨_, LabeledGraph.mem_presentedShift_iff.mpr
      ⟨_, mod2_mem_edgeShift (G := evenNonSyncGraph) (a := 0) (b := 1) rfl rfl, rfl⟩⟩
  · have hpos : 0 < u.length := List.length_pos_iff.mpr hu_ne
    obtain ⟨w, hw⟩ :=
      (evenZeroShiftGraph_isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil hu_ne).mp hu
    let u₀ : Fin 4 := if evenZeroShiftGraph.src (w.edges ⟨0, hpos⟩) then 0 else 1
    let f : ℕ → Fin 6 := fun k ↦ Nat.recOn k (evenNonSyncLiftEdge u₀ (w.edges ⟨0, hpos⟩))
      fun m prev ↦ if hm : m + 1 < u.length then
        evenNonSyncLiftEdge (evenNonSyncGraph.tgt prev) (w.edges ⟨m + 1, hm⟩) else 0
    have step (k : ℕ) (hk : k + 1 < u.length)
        (hfk : evenNonSyncToZeroHom.edgeMap (f k) = w.edges ⟨k, Nat.lt_of_succ_lt hk⟩) :=
      evenNonSyncLiftEdge_spec (evenNonSyncGraph.tgt (f k)) (w.edges ⟨k + 1, hk⟩)
        ((evenNonSyncToZeroHom.map_tgt _).symm.trans
          ((congrArg evenZeroShiftGraph.tgt hfk).trans (w.adj k hk)))
    have hf : ∀ (k : ℕ) (hk : k < u.length),
        evenNonSyncToZeroHom.edgeMap (f k) = w.edges ⟨k, hk⟩ := fun k ↦ by
      induction k with
      | zero => exact fun _ ↦ (evenNonSyncLiftEdge_spec u₀ (w.edges ⟨0, hpos⟩)
          (by dsimp [u₀]; cases evenZeroShiftGraph.src (w.edges ⟨0, hpos⟩) <;> rfl)).2
      | succ k ih =>
        exact fun hk ↦ by simpa [f, hk] using (step k hk (ih (Nat.lt_of_succ_lt hk))).2
    refine (evenNonSyncGraph_isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil hu_ne).mpr
      ⟨⟨fun i ↦ f i.1, fun i hi ↦ by simpa [f, hi] using (step i hi (hf i _)).1.symm⟩,
        (List.ext_getElem (by simp [hw]) fun i hi _ ↦ ?_).trans hw⟩
    rw [LabeledGraph.Walk.getElem_label, LabeledGraph.Walk.getElem_label,
      ← evenNonSyncToZeroHom.map_label, hf i (by simpa using hi)]
theorem mem_evenNonSyncGraph_presentedShift_iff {y : ℤ → Bool} :
    y ∈ evenNonSyncGraph.presentedShift ↔
      oneBlockCode Bool.not y ∈ evenShiftGraph.presentedShift := by
  rw [evenNonSyncGraph_presentedShift_eq, mem_evenZeroShiftGraph_presentedShift_iff]
theorem evenNonSyncGraph_isRegularGraph : IsRegularGraph evenNonSyncGraph := by
  have h12 : evenNonSyncGraph.vertexFollowerSet 2 = evenNonSyncGraph.vertexFollowerSet 1 := by
    simpa [evenNonSyncSymm] using evenNonSyncSymm.vertexFollowerSet_vertEquiv 1
  have hv1 : IsRegularVertex evenNonSyncGraph 1 := by
    refine isRegularVertex_iff_superset.mpr
      ⟨fun n ↦ if n % 2 = 0 then 2 else 3, mod2_mem_edgeShift rfl rfl, by simp, fun w hw ↦ ?_⟩
    obtain ⟨y, hy, hyneg, hypos⟩ := mem_rayFollowerSet_iff.mp hw
    obtain ⟨x, hx, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hy
    have hl : evenNonSyncGraph.label (x (-1)) = true := by
      simpa [oneBlockCode_apply] using hyneg (-1) le_rfl
    have hsrc0 : evenNonSyncGraph.src (x 0) = 1 ∨ evenNonSyncGraph.src (x 0) = 2 := by
      have hs := LabeledGraph.mem_edgeShift_iff.mp hx (-1)
      rw [show (-1 : ℤ) + 1 = 0 by omega] at hs; rw [← hs]
      revert hl; generalize x (-1) = e; intro hl; fin_cases e <;> simp at hl ⊢
    have hγ : (fun n : ℕ ↦ x (n : ℤ)) ∈ evenNonSyncGraph.oneSidedShift :=
      LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by
        simpa [Nat.cast_add, Nat.cast_one] using LabeledGraph.mem_edgeShift_iff.mp hx (n : ℤ)
    have hlbl : oneBlockCode evenNonSyncGraph.label (fun n : ℕ ↦ x (n : ℤ)) = w :=
      funext fun n ↦ by simpa [oneBlockCode_apply] using hypos n
    exact hsrc0.elim (fun h ↦ LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨_, hγ, h, hlbl⟩)
      fun h ↦ h12 ▸ LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨_, hγ, h, hlbl⟩
  exact isRegularGraph_iff.mpr fun v ↦ isRegularVertex_of_hasPosPath
    evenNonSyncGraph_isEssential.hasNoSinks evenNonSyncGraph_isRightResolving
    ((LabeledGraph.isStronglyConnected_iff.mp evenNonSyncGraph_isStronglyConnected).2 1 v) hv1
theorem not_exists_isMagicWord_evenNonSyncGraph :
    ∀ (m : List Bool) (v₀ : Fin 4), ¬ evenNonSyncGraph.IsMagicWord m v₀ := by
  intro m v₀ hm; obtain ⟨u, w, hw⟩ := (LabeledGraph.isMagicWord_iff.mp hm).2.1
  let w' : evenNonSyncGraph.AnchoredWalk (evenNonSyncSymm.vertEquiv u)
      (evenNonSyncSymm.vertEquiv v₀) m.length :=
    ⟨evenNonSyncSymm.toHom.mapWalk w.toWalk,
      fun hn ↦ by
        have hws := w.src_eq hn; rw [LabeledGraph.Walk.src_apply] at hws ⊢
        simpa [LabeledGraphHom.mapWalk_def, LabeledGraphEquiv.toHom_vertMap] using
          (evenNonSyncSymm.map_src _).trans (congrArg evenNonSyncSymm.vertEquiv hws),
      fun hn ↦ by
        have hwt := w.tgt_eq hn; rw [LabeledGraph.Walk.tgt_apply] at hwt ⊢
        simpa [LabeledGraphHom.mapWalk_def, LabeledGraphEquiv.toHom_vertMap] using
          (evenNonSyncSymm.map_tgt _).trans (congrArg evenNonSyncSymm.vertEquiv hwt),
      fun h0 ↦ congrArg evenNonSyncSymm.vertEquiv (w.eq_of_zero h0)⟩
  have heq := (LabeledGraph.isMagicWord_iff.mp hm).2.2 _ _ w'
    ((evenNonSyncSymm.toHom.label_mapWalk w.toWalk).trans hw)
  fin_cases v₀ <;> simp [evenNonSyncSymm] at heq

/-- Sharpness counterexample showing `IsRightResolving` cannot be dropped in `lemma_12_09_25b`
(Lemma `\label{12-09-25b}`): an essential `2`-vertex, `4`-edge graph presenting `⊤` with a
regular ray visiting the non-regular vertex `true`. -/
def counterexNonRRGraph : LabeledGraph Bool (Fin 4) Bool where
  src := fun | 0 => false | 1 => false | 2 => false | 3 => true
  tgt := fun | 0 => false | 1 => false | 2 => true | 3 => true
  label := fun | 0 => false | 1 => true | 2 => false | 3 => false
theorem counterexNonRRGraph_def : counterexNonRRGraph =
    ⟨fun | 0 => false | 1 => false | 2 => false | 3 => true,
     fun | 0 => false | 1 => false | 2 => true | 3 => true,
     fun | 0 => false | 1 => true | 2 => false | 3 => false⟩ := by rfl
@[simp, grind =] theorem counterexNonRRGraph_src (e : Fin 4) : counterexNonRRGraph.src e =
    match e with | 0 => false | 1 => false | 2 => false | 3 => true := by rfl
@[simp, grind =] theorem counterexNonRRGraph_tgt (e : Fin 4) : counterexNonRRGraph.tgt e =
    match e with | 0 => false | 1 => false | 2 => true | 3 => true := by rfl
@[simp, grind =] theorem counterexNonRRGraph_label (e : Fin 4) : counterexNonRRGraph.label e =
    match e with | 0 => false | 1 => true | 2 => false | 3 => false := by rfl
theorem counterexNonRRGraph_isEssential : counterexNonRRGraph.IsEssential :=
  LabeledGraph.isEssential_iff.mpr
    ⟨LabeledGraph.hasNoSinks_iff.mpr fun b ↦ by cases b <;> [exact ⟨0, rfl⟩; exact ⟨3, rfl⟩],
     LabeledGraph.hasNoSources_iff.mpr fun b ↦ by cases b <;> [exact ⟨0, rfl⟩; exact ⟨3, rfl⟩]⟩
theorem not_counterexNonRRGraph_isRightResolving :
    ¬ counterexNonRRGraph.IsRightResolving := fun h ↦ by
  have h02 : (0 : Fin 4) = 2 := (LabeledGraph.isRightResolving_iff.mp h) 0 2 rfl rfl; omega
theorem counterexNonRRGraph_presentedShift_eq_top : counterexNonRRGraph.presentedShift = ⊤ :=
  top_unique fun y _ ↦ LabeledGraph.mem_presentedShift_iff.mpr
    ⟨fun i ↦ if y i then 1 else 0, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ by
      split_ifs <;> rfl, funext fun i ↦ by cases h1 : y i <;> simp [oneBlockCode_apply, h1]⟩
theorem not_isRegularVertex_counterexNonRRGraph_true :
    ¬ IsRegularVertex counterexNonRRGraph true := by
  intro hreg; obtain ⟨z, _, _, hzeq⟩ := isRegularVertex_iff.mp hreg
  exact not_mem_vFS (w := fun _ : ℕ ↦ true) (a := true)
    (fun e hs hl ↦ by fin_cases e <;> simp at hs hl) rfl <|
    hzeq ▸ mem_rayFollowerSet_iff.mpr
      ⟨fun i ↦ if i ≤ -1 then counterexNonRRGraph.label (z i) else true,
        counterexNonRRGraph_presentedShift_eq_top ▸ Subshift.mem_top _,
        fun i hi ↦ by simp [hi, oneBlockCode_apply],
        fun n ↦ by simp [show ¬ (n : ℤ) ≤ -1 by omega]⟩
/-- Sharpness counterexample showing `IsRightResolving` cannot be dropped in `lemma_12_09_25b`
(Lemma `\label{12-09-25b}`): `counterexNonRRGraph` is essential and admits a regular ray whose
edge at coordinate `1` has non-regular source vertex `true`. -/
theorem lemma_12_09_25b_counterexample :
    counterexNonRRGraph.IsEssential ∧
      ∃ x : counterexNonRRGraph.edgeShift,
        x ∈ regularRays counterexNonRRGraph ∧
          ¬ IsRegularVertex counterexNonRRGraph (counterexNonRRGraph.src (x.1 1)) := by
  let x₀ : ℤ → Fin 4 := fun i ↦ if i ≤ -1 then 0 else if i = 0 then 2 else 3
  refine ⟨counterexNonRRGraph_isEssential,
    ⟨x₀, piecewise_ray_mem_edgeShift 0 2 3 rfl rfl rfl rfl⟩, ?_,
    by simpa [x₀] using not_isRegularVertex_counterexNonRRGraph_true⟩
  rw [mem_regularRays_iff, Subshift.isRegularPoint_iff]; intro y hy
  obtain ⟨N, hN⟩ := Subshift.isBackwardAsymptotic_iff.mp (Subshift.mem_unstableSet_iff.mp hy)
  let M : ℤ := min N (-1)
  let z : ℤ → Fin 4 := fun i ↦ if i ≤ M then 0 else if y.1 i then 1 else 0
  have hz : z ∈ counterexNonRRGraph.edgeShift := LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ by
    have h01 : ∀ j : ℤ, z j = 0 ∨ z j = 1 := fun j ↦ by dsimp [z]; split_ifs <;> simp
    rcases h01 i with h | h <;> rcases h01 (i + 1) with h' | h' <;> simp [h, h']
  refine ⟨⟨z, hz⟩, Subshift.mem_unstableSet_iff.mpr (Subshift.isBackwardAsymptotic_iff.mpr
    ⟨M, fun i hi ↦ by simp [z, hi, x₀, hi.trans (min_le_right N (-1))]⟩),
    Subtype.ext (funext fun i ↦ ?_)⟩
  by_cases hiM : i ≤ M
  · simpa [z, hiM, x₀, hiM.trans (min_le_right N (-1)), LabeledGraph.coe_labelMap_apply] using
      (hN i (hiM.trans (min_le_left N (-1)))).symm
  · simp only [LabeledGraph.coe_labelMap_apply, z, hiM, ↓reduceIte]; cases y.1 i <;> rfl

/-- Example `\label{03-10-25a}` / Fig. `\label{11-09-25cx}`: the `3`-vertex, `5`-edge future cover
of the even shift (`a=0, b=1, c=2`). -/
def evenFutureGraph : LabeledGraph (Fin 3) (Fin 5) Bool where
  src := fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 2
  tgt := fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 2
  label := fun | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false
theorem evenFutureGraph_def : evenFutureGraph =
    ⟨fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 2,
     fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 2,
     fun | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false⟩ := by rfl
@[simp, grind =] theorem evenFutureGraph_src (e : Fin 5) : evenFutureGraph.src e =
    match e with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 2 := by rfl
@[simp, grind =] theorem evenFutureGraph_tgt (e : Fin 5) : evenFutureGraph.tgt e =
    match e with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 2 := by rfl
@[simp, grind =] theorem evenFutureGraph_label (e : Fin 5) : evenFutureGraph.label e =
    match e with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false := by rfl
theorem evenFutureGraph_isEssential : evenFutureGraph.IsEssential :=
  LabeledGraph.isEssential_iff.mpr
    ⟨LabeledGraph.hasNoSinks_iff.mpr fun v ↦
       ⟨if v = 0 then 0 else if v = 1 then 1 else 4, by fin_cases v <;> rfl⟩,
     LabeledGraph.hasNoSources_iff.mpr fun v ↦
       ⟨if v = 0 then 1 else if v = 1 then 0 else 4, by fin_cases v <;> rfl⟩⟩
theorem evenFutureGraph_isRightResolving : evenFutureGraph.IsRightResolving :=
  LabeledGraph.isRightResolving_iff.mpr fun e₁ e₂ hs hl ↦ by
    fin_cases e₁ <;> fin_cases e₂ <;> simp at hs hl ⊢
theorem evenFutureGraph_isFollowerSeparated : evenFutureGraph.IsFollowerSeparated := by
  let rT : ℕ → Bool := fun _ ↦ true; let rFT : ℕ → Bool := fun n ↦ decide (n ≠ 0)
  have hrTn1 : rT ∉ evenFutureGraph.vertexFollowerSet 1 :=
    not_mem_vFS (a := true) (fun e hs hl ↦ by fin_cases e <;> simp at hs hl) rfl
  have hrFTn0 : rFT ∉ evenFutureGraph.vertexFollowerSet 0 := by
    intro hmem; obtain ⟨γ, hγ, hsrc, hlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hmem
    have h0 : evenFutureGraph.label (γ 0) = false := by simpa [rFT] using congrFun hlbl 0
    have h1 : evenFutureGraph.label (γ 1) = true := by simpa [rFT] using congrFun hlbl 1
    have hadj := LabeledGraph.mem_oneSidedShift_iff.mp hγ 0
    revert hsrc h0 hadj h1; generalize γ 0 = e₀; generalize γ 1 = e₁
    intro h s a t; fin_cases e₀ <;> fin_cases e₁ <;> simp at h s a t
  rw [LabeledGraph.isFollowerSeparated_iff]; intro u v huv
  fin_cases u <;> fin_cases v <;> first
    | rfl
    | exact False.elim (hrTn1 (huv ▸ LabeledGraph.mem_vertexFollowerSet_iff.mpr
        ⟨fun _ ↦ 2, LabeledGraph.mem_oneSidedShift_iff.mpr fun _ ↦ rfl, rfl, rfl⟩))
    | exact False.elim (hrTn1 (huv ▸ LabeledGraph.mem_vertexFollowerSet_iff.mpr
        ⟨fun n ↦ if n = 0 then 3 else 2,
          LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by cases n <;> simp, rfl,
          funext fun n ↦ by cases n <;> simp [rT]⟩))
    | exact False.elim (hrFTn0 (huv ▸ LabeledGraph.mem_vertexFollowerSet_iff.mpr
        ⟨fun n ↦ if n = 0 then 4 else if n = 1 then 3 else 2,
          LabeledGraph.mem_oneSidedShift_iff.mpr fun n ↦ by rcases n with _ | _ | k <;> simp,
          rfl, funext fun n ↦ by rcases n with _ | _ | k <;> simp [rFT]⟩))
private def evenZeroToFutureHom : LabeledGraphHom evenZeroShiftGraph evenFutureGraph where
  vertMap b := if b then 1 else 0; edgeMap := fun | 0 => 2 | 1 => 0 | 2 => 1
  map_src e := by fin_cases e <;> simp
  map_tgt e := by fin_cases e <;> simp
  map_label e := by fin_cases e <;> simp
theorem evenFutureGraph_presentedShift_eq :
    evenFutureGraph.presentedShift = evenZeroShiftGraph.presentedShift := by
  refine le_antisymm evenZeroToFutureHom.presentedShift_le
    (Subshift.le_iff_biLanguage_subset.mpr fun u hu ↦ ?_) |>.symm
  rcases eq_or_ne u [] with rfl | hu_ne
  · exact nil_mem_biLanguage_iff.mpr ⟨_, LabeledGraph.mem_presentedShift_iff.mpr
      ⟨_, mod2_mem_edgeShift (G := evenZeroShiftGraph) (a := 1) (b := 2) (by simp) (by simp),
        rfl⟩⟩
  · obtain ⟨w, hw⟩ :=
      (evenFutureGraph_isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil hu_ne).mp hu
    refine (evenZeroShiftGraph_isEssential.mem_biLanguage_presentedShift_iff_of_ne_nil hu_ne).mpr
      ?_
    have hedge : ∀ {a b : ℕ} (ha : a < u.length) (hb : b < u.length),
        a = b → w.edges ⟨a, ha⟩ = w.edges ⟨b, hb⟩ := by rintro a _ ha hb rfl; rfl
    by_cases hP : ∃ i : ℕ, ∃ hi : i < u.length, w.edges ⟨i, hi⟩ ≠ 4
    · let liftCore : Fin 5 → Fin 3 := fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 0 | 4 => 0
      have hcore_lbl : ∀ e : Fin 5, e ≠ 4 → evenZeroShiftGraph.label (liftCore e) =
          evenFutureGraph.label e := fun e he ↦ by fin_cases e <;> simp_all [liftCore]
      have hcore_adj : ∀ e₁ e₂ : Fin 5, e₁ ≠ 4 → e₂ ≠ 4 → e₂ ≠ 3 →
          evenFutureGraph.tgt e₁ = evenFutureGraph.src e₂ →
          evenZeroShiftGraph.tgt (liftCore e₁) = evenZeroShiftGraph.src (liftCore e₂) :=
        fun e₁ e₂ h1 h2 h3 hadj ↦ by fin_cases e₁ <;> fin_cases e₂ <;> simp_all [liftCore]
      let m : ℕ := Nat.find hP
      obtain ⟨hm_lt, hm_ne4⟩ : ∃ hm : m < u.length, w.edges ⟨m, hm⟩ ≠ 4 := Nat.find_spec hP
      have hpre4 (i : ℕ) (hi : i < m) : w.edges ⟨i, lt_trans hi hm_lt⟩ = 4 :=
        not_not.mp fun hne ↦ Nat.find_min hP hi ⟨lt_trans hi hm_lt, hne⟩
      have htail (i : ℕ) (hi : i < u.length) (hm : m ≤ i) :
          w.edges ⟨i, hi⟩ ≠ 4 ∧ (m < i → w.edges ⟨i, hi⟩ ≠ 3) := by
        induction i with
        | zero =>
          have hm0 : m = 0 := by omega
          exact ⟨fun heq ↦ hm_ne4 ((hedge hi hm_lt hm0.symm).symm.trans heq), fun h ↦ by omega⟩
        | succ j ih =>
          rcases eq_or_lt_of_le hm with hmj | hmj
          · exact ⟨fun heq ↦ hm_ne4 ((hedge hi hm_lt hmj.symm).symm.trans heq),
              fun h ↦ by omega⟩
          · have hj := (ih (by omega) (by omega)).1; have hadj := w.adj j hi
            revert hj hadj; generalize w.edges ⟨j, _⟩ = e₀
            generalize w.edges ⟨j + 1, hi⟩ = e₁; intro h1 h2
            fin_cases e₀ <;> fin_cases e₁ <;> simp at h1 h2 ⊢
      let w' : evenZeroShiftGraph.Walk u.length :=
        { edges := fun i ↦
            if i.1 < m then if (m - i.1) % 2 = 1 then 2 else 1 else liftCore (w.edges i)
          adj := fun i hi ↦ by
            by_cases hi1 : i + 1 < m
            · rcases Nat.mod_two_eq_zero_or_one (m - (i + 1)) with hp | hp <;> simp [
                show i < m by omega, hi1, hp,
                show (m - i) % 2 = 1 - (m - (i + 1)) % 2 by omega]
            · by_cases hi0 : i < m
              · have hm_eq : m = i + 1 := by omega
                have hadj := w.adj i hi; rw [hpre4 i hi0] at hadj
                have hne' : w.edges ⟨i + 1, hi⟩ ≠ 4 := fun heq ↦
                  hm_ne4 ((hedge hi hm_lt hm_eq.symm).symm.trans heq)
                have h3 : w.edges ⟨i + 1, hi⟩ = 3 := by
                  revert hadj hne'; generalize w.edges ⟨i + 1, hi⟩ = e; intro h1 h2
                  fin_cases e <;> simp at h1 h2 ⊢
                simp [hm_eq, h3, liftCore, show i + 1 - i = 1 by omega]
              · have h34 := htail (i + 1) hi (by omega)
                simpa [hi0, hi1] using hcore_adj _ _ (htail i (by omega) (by omega)).1
                  h34.1 (h34.2 (by omega)) (w.adj i hi) }
      refine ⟨w', (List.ext_getElem (by simp [hw]) fun i hi _ ↦ ?_).trans hw⟩
      rw [LabeledGraph.Walk.getElem_label, LabeledGraph.Walk.getElem_label]; dsimp only [w']
      by_cases him : i < m
      · rcases Nat.mod_two_eq_zero_or_one (m - i) with hp | hp <;> simp [him, hpre4 i him, hp]
      · simp only [him, ↓reduceIte]; exact hcore_lbl _ (htail i (by simpa using hi) (by omega)).1
    · push Not at hP
      refine ⟨⟨fun i ↦ if i.1 % 2 = 0 then 1 else 2, fun i _ ↦ by
        rcases Nat.mod_two_eq_zero_or_one i with hp | hp <;>
          simp [hp, show (i + 1) % 2 = 1 - i % 2 by omega]⟩,
        (List.ext_getElem (by simp [hw]) fun i hi _ ↦ by
          rw [LabeledGraph.Walk.getElem_label, LabeledGraph.Walk.getElem_label,
            hP i (by simpa using hi)]
          rcases Nat.mod_two_eq_zero_or_one i with hp | hp <;> simp [hp]).trans hw⟩
theorem mem_evenFutureGraph_presentedShift_iff {y : ℤ → Bool} :
    y ∈ evenFutureGraph.presentedShift ↔
      oneBlockCode Bool.not y ∈ evenShiftGraph.presentedShift := by
  rw [evenFutureGraph_presentedShift_eq, mem_evenZeroShiftGraph_presentedShift_iff]
theorem evenFutureGraph_isRegularGraph : IsRegularGraph evenFutureGraph := by
  have hv2 : IsRegularVertex evenFutureGraph 2 := by
    refine isRegularVertex_iff_superset.mpr
      ⟨fun _ ↦ 4, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ rfl, rfl, fun w hw ↦ ?_⟩
    obtain ⟨y, hy, _, hypos⟩ := mem_rayFollowerSet_iff.mp hw
    obtain ⟨x, hx, rfl⟩ := LabeledGraph.mem_presentedShift_iff.mp hy
    have hwk (k : ℕ) : w k = evenFutureGraph.label (x (k : ℤ)) := by
      simpa [oneBlockCode_apply] using (hypos k).symm
    by_cases htrue : ∃ n : ℕ, evenFutureGraph.label (x (n : ℤ)) = true
    · let n₀ : ℕ := Nat.find htrue; have hn₀ := Nat.find_spec htrue
      have htgt0 : evenFutureGraph.tgt (x (n₀ : ℤ)) = 0 := by
        revert hn₀; generalize x (n₀ : ℤ) = e; intro h; fin_cases e <;> simp at h ⊢
      let γ : ℕ → Fin 5 := fun k ↦ if k < n₀ then 4 else if k = n₀ then 3 else x (k : ℤ)
      have hγ : γ ∈ evenFutureGraph.oneSidedShift :=
        LabeledGraph.mem_oneSidedShift_iff.mpr fun k ↦ by
          rcases lt_trichotomy k n₀ with hk | rfl | hk
          · by_cases hk1 : k + 1 < n₀ <;>
              simp [γ, hk, hk1, show k + 1 = n₀ ↔ ¬ k + 1 < n₀ by omega]
          · simpa [γ, Nat.cast_add, Nat.cast_one] using htgt0.symm.trans
              (by simpa [Nat.cast_add, Nat.cast_one] using
                LabeledGraph.mem_edgeShift_iff.mp hx (n₀ : ℤ))
          · simpa [γ, show ¬ k < n₀ by omega, hk.ne', show ¬ k + 1 < n₀ by omega,
              show k + 1 ≠ n₀ by omega, Nat.cast_add, Nat.cast_one] using
              LabeledGraph.mem_edgeShift_iff.mp hx (k : ℤ)
      refine LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨γ, hγ, by
        by_cases h0 : 0 < n₀ <;> simp [γ, h0, show ¬ 0 < n₀ → n₀ = 0 by omega], funext fun k ↦ ?_⟩
      rw [hwk k, oneBlockCode_apply]
      rcases lt_trichotomy k n₀ with hk | rfl | hk
      · rw [Bool.eq_false_iff.mpr (Nat.find_min htrue hk)]; simp [γ, hk]
      · rw [hn₀]; simp [γ]
      · simp [γ, show ¬ k < n₀ by omega, hk.ne']
    · push Not at htrue
      refine LabeledGraph.mem_vertexFollowerSet_iff.mpr ⟨fun _ ↦ 4,
        LabeledGraph.mem_oneSidedShift_iff.mpr fun _ ↦ rfl, rfl, funext fun k ↦ ?_⟩
      rw [hwk k, Bool.eq_false_iff.mpr (htrue k)]; rfl
  have hv0 := isRegularVertex_of_hasPosPath evenFutureGraph_isEssential.hasNoSinks
    evenFutureGraph_isRightResolving (LabeledGraph.HasPosPath.of_edge (G := evenFutureGraph) 3) hv2
  rw [isRegularGraph_iff]; intro v; fin_cases v
  · exact hv0
  · exact isRegularVertex_of_hasPosPath evenFutureGraph_isEssential.hasNoSinks
      evenFutureGraph_isRightResolving (LabeledGraph.HasPosPath.of_edge (G := evenFutureGraph) 0)
      hv0
  · exact hv2

/-- First period-`2` ray in `evenFutureGraph.edgeShift` alternating `0, 1, 0, 1, …`. -/
def evenFutureGraphPer2A : evenFutureGraph.edgeShift :=
  ⟨fun n ↦ if n % 2 = 0 then 0 else 1, mod2_mem_edgeShift rfl rfl⟩
/-- Second period-`2` ray in `evenFutureGraph.edgeShift` alternating `1, 0, 1, 0, …`. -/
def evenFutureGraphPer2B : evenFutureGraph.edgeShift :=
  ⟨fun n ↦ if n % 2 = 0 then 1 else 0, mod2_mem_edgeShift rfl rfl⟩
theorem evenFutureGraphPer2A_def :
    evenFutureGraphPer2A.1 = fun n : ℤ ↦ if n % 2 = 0 then (0 : Fin 5) else 1 := by rfl
theorem evenFutureGraphPer2B_def :
    evenFutureGraphPer2B.1 = fun n : ℤ ↦ if n % 2 = 0 then (1 : Fin 5) else 0 := by rfl
@[simp, grind =] theorem evenFutureGraphPer2A_apply (n : ℤ) :
    evenFutureGraphPer2A.1 n = if n % 2 = 0 then 0 else 1 := by rfl
@[simp, grind =] theorem evenFutureGraphPer2B_apply (n : ℤ) :
    evenFutureGraphPer2B.1 n = if n % 2 = 0 then 1 else 0 := by rfl
theorem evenFutureGraph_periodTwo_mem :
    (evenFutureGraph.edgeShift.restrictShift 2 evenFutureGraphPer2A = evenFutureGraphPer2A ∧
      evenFutureGraph.edgeShift.restrictShift 1 evenFutureGraphPer2A ≠ evenFutureGraphPer2A) ∧
    (evenFutureGraph.edgeShift.restrictShift 2 evenFutureGraphPer2B = evenFutureGraphPer2B ∧
      evenFutureGraph.edgeShift.restrictShift 1 evenFutureGraphPer2B ≠ evenFutureGraphPer2B) ∧
    evenFutureGraphPer2A ≠ evenFutureGraphPer2B :=
  ⟨⟨Subtype.ext (funext fun _ ↦ by simp [Subshift.coe_restrictShift, shift_apply]),
      fun h ↦ by simpa using congrArg (fun x : evenFutureGraph.edgeShift ↦ x.1 0) h⟩,
    ⟨Subtype.ext (funext fun _ ↦ by simp [Subshift.coe_restrictShift, shift_apply]),
      fun h ↦ by simpa using congrArg (fun x : evenFutureGraph.edgeShift ↦ x.1 0) h⟩,
    fun h ↦ by simpa using congrArg (fun x : evenFutureGraph.edgeShift ↦ x.1 0) h⟩
theorem evenFutureGraph_periodTwo_not_mem_regularRays :
    evenFutureGraphPer2A ∉ regularRays evenFutureGraph ∧
      evenFutureGraphPer2B ∉ regularRays evenFutureGraph := by
  let x' : ℤ → Fin 5 := fun i ↦ if i ≤ -1 then 4 else if i = 0 then 3 else 2
  have hbad (p : evenFutureGraph.edgeShift) (k : ℤ) (htgt : evenFutureGraph.tgt (p.1 k) = 1)
      (hp : ∀ i : ℤ, evenFutureGraph.label (p.1 i) = false) :
      p ∉ regularRays evenFutureGraph := fun hreg ↦ by
    have h0 := (lemma_02_09_25x evenFutureGraph_isRightResolving p).mp hreg k
    rw [htgt] at h0
    exact not_mem_vFS (w := fun n ↦ evenFutureGraph.label (x' (n : ℤ))) (a := true)
      (fun e hs hl ↦ by fin_cases e <;> simp at hs hl) rfl <|
      h0 ▸ mem_rayFollowerSet_iff.mpr ⟨oneBlockCode evenFutureGraph.label x',
        LabeledGraph.mem_presentedShift_iff.mpr
          ⟨x', piecewise_ray_mem_edgeShift 4 3 2 rfl rfl rfl rfl, rfl⟩,
        fun i hi ↦ by
          simpa [oneBlockCode_apply, x', hi, shift_apply] using (hp (k + 1 + i)).symm,
        fun n ↦ rfl⟩
  exact ⟨hbad _ 0 (by simp) (fun _ ↦ by simp; split_ifs <;> rfl),
    hbad _ (-1) (by simp) (fun _ ↦ by simp; split_ifs <;> rfl)⟩
theorem evenFutureGraph_eq_periodTwo_of_period_two (x : evenFutureGraph.edgeShift)
    (h2 : evenFutureGraph.edgeShift.restrictShift 2 x = x)
    (h1 : evenFutureGraph.edgeShift.restrictShift 1 x ≠ x) :
    x = evenFutureGraphPer2A ∨ x = evenFutureGraphPer2B := by
  have hx2 : ∀ n : ℤ, x.1 (n + 2) = x.1 n := fun n ↦ by
    simpa [Subshift.coe_restrictShift, shift_apply, add_comm] using
      congrArg (fun z : evenFutureGraph.edgeShift ↦ z.1 n) h2
  have hx_mod := int_period_two hx2
  have hadj0 : evenFutureGraph.tgt (x.1 0) = evenFutureGraph.src (x.1 1) := by
    simpa using LabeledGraph.mem_edgeShift_iff.mp x.2 0
  have hadj1 : evenFutureGraph.tgt (x.1 1) = evenFutureGraph.src (x.1 0) := by
    have h := LabeledGraph.mem_edgeShift_iff.mp x.2 1
    rwa [show (1 : ℤ) + 1 = 0 + 2 by rfl, hx2 0] at h
  have hne : x.1 0 ≠ x.1 1 := fun heq ↦ h1 <| Subtype.ext <| funext fun n ↦ by
    rw [Subshift.coe_restrictShift, shift_apply, hx_mod (1 + n), hx_mod n]
    by_cases hn : n % 2 = 0 <;> simp [hn, show (1 + n) % 2 = 0 ↔ n % 2 ≠ 0 by omega, heq]
  have h01 : (x.1 0 = 0 ∧ x.1 1 = 1) ∨ (x.1 0 = 1 ∧ x.1 1 = 0) := by
    revert hadj0 hadj1 hne; generalize x.1 0 = a; generalize x.1 1 = b; intro h1 h2 h3
    fin_cases a <;> fin_cases b <;> simp at h1 h2 h3 ⊢
  rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [left; right] <;>
    (ext n; rw [hx_mod n, ha, hb]; rfl)

end ExamplesAndCounterexamples

end Papers.arxiv_2512_01368
