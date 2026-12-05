module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wagner da Rocha, Carlile Lavor, Leo
   Liberti, Leticia de Melo Costa, Leonardo D. Secchin, Therese E. Malliavin, "An Angle-Based
   Algorithmic Framework for the Interval Discretizable Distance Geometry Problem",
   arXiv:2508.09143 (v3), https://arxiv.org/abs/2508.09143. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09143.SolutionCardinality

/-!
# Recursive Branch-and-Prune Search (`iBP`, `iABP`, `iTBP`)

Recursive backtracking search algorithms for `iDDGP` instances in `EuclideanSpace ℝ (Fin 3)`,
bridging `IsIDDGPOrder` to explicit predecessor reference triples `IsValidRefTriple`, proving
end-to-end realization soundness for `ibpSearch`, `iabpSearch`, and `itbpSearch`, and establishing
non-degenerate realization completeness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_09143.IDGPInstance.IsValidRefTriple`,
  `Papers.arxiv_2508_09143.IDGPInstance.IsIDDGPOrder.exists_validRefTriple`,
  `Papers.arxiv_2508_09143.IDGPInstance.primaryTorsionSet`: predecessor reference triples
  extracted from an `iDDGP` ordering and static primary torsion intervals `𝒯_i^0`.
* `Papers.arxiv_2508_09143.ibpSearch`, `Papers.arxiv_2508_09143.iabpSearch`,
  `Papers.arxiv_2508_09143.itbpSearch`,
  `Papers.arxiv_2508_09143.itbpSearch_none_eq_iabpSearch`: recursive `iBP`, `iABP`, and `iTBP`
  search procedures (`Algorithm 1` and `Algorithm 2`).
* `Papers.arxiv_2508_09143.ibpSearch_sound`, `Papers.arxiv_2508_09143.iabpSearch_sound`,
  `Papers.arxiv_2508_09143.itbpSearch_sound`: end-to-end realization soundness.
* `Papers.arxiv_2508_09143.ibpSearch_eq_some_of_realization`,
  `Papers.arxiv_2508_09143.itbpSearch_eq_some_of_realization`,
  `Papers.arxiv_2508_09143.iabpSearch_eq_some_of_realization`: non-degenerate realization
  completeness for `iBP`, `iTBP`, and `iABP`.

## Source correspondence

* `arXiv:2508.09143v3`, `2026_jogo.tex`:
  * Section 2 & Algorithm 1: `ibpSearch`, `ibpSearch_sound`, `ibpSearch_eq_some_of_realization`.
  * Section 3 `iABP`, `iTBP`, & Algorithm 2: `itbpSearch`, `iabpSearch`,
    `itbpSearch_none_eq_iabpSearch`, `itbpSearch_sound`, `iabpSearch_sound`,
    `itbpSearch_eq_some_of_realization`, `iabpSearch_eq_some_of_realization`.
-/

public section

namespace Papers.arxiv_2508_09143

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

section BranchAndPrune

variable {V : Type*}

private lemma exists_of_findSome?_eq_some {α β : Type*} {l : List α} {f : α → Option β} {y : β}
    (h : l.findSome? f = some y) : ∃ a ∈ l, f a = some y := by
  rcases List.findSome?_eq_some_iff.mp h with ⟨l₁, a, l₂, rfl, hfa, _⟩; exact ⟨a, by simp, hfa⟩

/-- Predicate stating that `refTriple` assigns to each vertex `i` (`3 ≤ i`) three predecessors
`(i₁, i₂, i₃)` satisfying condition `S2` of an `iDDGP` ordering. -/
def IDGPInstance.IsValidRefTriple (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V)
    (refTriple : Fin n → Fin n × Fin n × Fin n) : Prop :=
  ∀ i : Fin n, 3 ≤ i.val →
    let (i₁, i₂, i₃) := refTriple i
    i₁ < i ∧ i₂ < i ∧ i₃ < i ∧ v i₃ ∈ I.neighbors (v i) ∧
      s(v i, v i₂) ∈ I.exactEdges ∧ s(v i, v i₁) ∈ I.exactEdges ∧
      I.IsExactTriangleClique (v i₃) (v i₂) (v i₁)

@[simp]
theorem IDGPInstance.isValidRefTriple_iff (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V)
    (refTriple : Fin n → Fin n × Fin n × Fin n) :
    I.IsValidRefTriple v refTriple ↔
      ∀ i : Fin n, 3 ≤ i.val →
        let (i₁, i₂, i₃) := refTriple i
        i₁ < i ∧ i₂ < i ∧ i₃ < i ∧ v i₃ ∈ I.neighbors (v i) ∧
          s(v i, v i₂) ∈ I.exactEdges ∧ s(v i, v i₁) ∈ I.exactEdges ∧
          I.IsExactTriangleClique (v i₃) (v i₂) (v i₁) := by
  rfl

/-- Every `iDDGP` ordering admits a predecessor triple assignment `refTriple` satisfying
`IsValidRefTriple`. -/
theorem IDGPInstance.IsIDDGPOrder.exists_validRefTriple {I : IDGPInstance V} {n : ℕ}
    {v : Fin n ≃ V} (hOrd : I.IsIDDGPOrder v) :
    ∃ refTriple : Fin n → Fin n × Fin n × Fin n, I.IsValidRefTriple v refTriple := by
  classical
  have hS2 : ∀ i : Fin n,
      ∃ t : Fin n × Fin n × Fin n, 3 ≤ i.val →
        t.1 < i ∧ t.2.1 < i ∧ t.2.2 < i ∧ v t.2.2 ∈ I.neighbors (v i) ∧
          s(v i, v t.2.1) ∈ I.exactEdges ∧ s(v i, v t.1) ∈ I.exactEdges ∧
          I.IsExactTriangleClique (v t.2.2) (v t.2.1) (v t.1) := fun i ↦ by
    by_cases hi : 3 ≤ i.val
    · rcases ((I.isIDDGPOrder_iff v).mp hOrd).2.2 i hi with ⟨i₁, i₂, i₃, h⟩
      exact ⟨(i₁, i₂, i₃), fun _ ↦ h⟩
    · exact ⟨(i, i, i), fun h ↦ absurd h hi⟩
  exact ⟨fun i ↦ (hS2 i).choose, fun i hi ↦ (hS2 i).choose_spec hi⟩

/-- Static primary torsion interval `𝒯_i^0` determined by the exact reference distances of vertex
`i` in an `iDDGP` ordering. -/
noncomputable def IDGPInstance.primaryTorsionSet (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V)
    (refTriple : Fin n → Fin n × Fin n × Fin n) (i : Fin n) : Set ℝ :=
  let (i₁, i₂, i₃) := refTriple i
  torsionIntervalSet
    (torsionParamP (I.exactDist (v i₁) (v i₂)) (I.exactDist (v i₃) (v i₂))
      (I.exactDist (v i₃) (v i₁)) (I.exactDist (v i) (v i₂)) (I.exactDist (v i) (v i₁)))
    (torsionParamQ (I.exactDist (v i₁) (v i₂)) (I.exactDist (v i₃) (v i₂))
      (I.exactDist (v i₃) (v i₁)) (I.exactDist (v i) (v i₂)) (I.exactDist (v i) (v i₁)))
    (I.distInterval (v i) (v i₃))

private def IsPartialRealization (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V) {k : ℕ}
    (hk : k ≤ n) (x : Fin k → Vec3) : Prop :=
  ∀ a b : Fin k, I.graph.Adj (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩)
      (v ⟨b.val, Nat.lt_of_lt_of_le b.isLt hk⟩) →
    ‖x a - x b‖ ∈ I.distInterval (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩)
      (v ⟨b.val, Nat.lt_of_lt_of_le b.isLt hk⟩)

private lemma isPartialRealization_snoc {I : IDGPInstance V} {n k : ℕ} {v : Fin n ≃ V}
    {hkLt : k < n} {x : Fin k → Vec3} {xk : Vec3} (hPrev : IsPartialRealization I v hkLt.le x)
    (hStep : ∀ j : Fin k, I.graph.Adj (v ⟨k, hkLt⟩) (v ⟨j.val, Nat.lt_trans j.isLt hkLt⟩) →
      ‖x j - xk‖ ∈ I.distInterval (v ⟨k, hkLt⟩) (v ⟨j.val, Nat.lt_trans j.isLt hkLt⟩)) :
    IsPartialRealization I v (Nat.succ_le_of_lt hkLt) (Fin.snoc x xk) := by
  intro a b
  refine Fin.lastCases ?_ (fun a' ↦ ?_) a
  · refine Fin.lastCases (fun h ↦ (I.graph.loopless.irrefl _ h).elim) (fun b' h ↦ ?_) b
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc] at h ⊢
    rw [norm_sub_rev]; exact hStep b' h
  · refine Fin.lastCases (fun h ↦ ?_) (fun b' h ↦ ?_) b
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc] at h ⊢
      rw [I.distInterval_symm]; exact hStep a' h.symm
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc] at h ⊢; exact hPrev a' b' h

private lemma isRealization_of_partial_full {I : IDGPInstance V} {n : ℕ} {v : Fin n ≃ V}
    {k : ℕ} (hk : k = n) {x : Fin k → Vec3} (hPart : IsPartialRealization I v hk.le x) :
    I.IsRealization (fun u ↦ x ⟨(v.symm u).val, hk ▸ (v.symm u).isLt⟩) := by
  rw [IDGPInstance.isRealization_iff]; intro u w hAdj
  let a : Fin k := ⟨(v.symm u).val, hk ▸ (v.symm u).isLt⟩
  let b : Fin k := ⟨(v.symm w).val, hk ▸ (v.symm w).isLt⟩
  have ha : (⟨a.val, Nat.lt_of_lt_of_le a.isLt hk.le⟩ : Fin n) = v.symm u := Fin.ext rfl
  have hb : (⟨b.val, Nat.lt_of_lt_of_le b.isLt hk.le⟩ : Fin n) = v.symm w := Fin.ext rfl
  simpa [a, b, ha, hb, IDGPInstance.mem_distInterval_iff] using
    hPart a b (by simpa [ha, hb] using hAdj)

private lemma norm_eq_exactDist_of_exactEdge {I : IDGPInstance V} {u w : V} {xu xw : Vec3}
    (hEx : s(u, w) ∈ I.exactEdges) (hMem : ‖xu - xw‖ ∈ I.distInterval u w) :
    ‖xu - xw‖ = I.exactDist u w := by
  rw [IDGPInstance.mem_exactEdges_iff] at hEx; rw [IDGPInstance.mem_distInterval_iff] at hMem
  rw [IDGPInstance.exactDist_def]; linarith

private noncomputable def extraPredList (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V)
    {k : ℕ} (hkLt : k < n) (i₁ i₂ i₃ : Fin n) : List (Fin k) := by
  classical
  exact (List.finRange k).filter fun j ↦
    decide (I.graph.Adj (v ⟨k, hkLt⟩) (v ⟨j.val, Nat.lt_trans j.isLt hkLt⟩) ∧
      j.val ≠ i₁.val ∧ j.val ≠ i₂.val ∧ j.val ≠ i₃.val)

private lemma mem_extraPredList_iff {I : IDGPInstance V} {n k : ℕ} {v : Fin n ≃ V}
    {hkLt : k < n} {i₁ i₂ i₃ : Fin n} {j : Fin k} :
    j ∈ extraPredList I v hkLt i₁ i₂ i₃ ↔
      I.graph.Adj (v ⟨k, hkLt⟩) (v ⟨j.val, Nat.lt_trans j.isLt hkLt⟩) ∧
        j.val ≠ i₁.val ∧ j.val ≠ i₂.val ∧ j.val ≠ i₃.val := by
  classical
  simp [extraPredList]

private noncomputable def ibpSearchAux (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V)
    (refTriple : Fin n → Fin n × Fin n × Fin n) (sampler : Fin n → Set ℝ → List ℝ) :
    (rem k : ℕ) → (k + rem = n) → (Fin k → Vec3) → Option (V → Vec3)
  | 0, k, _, x => some fun u ↦ x ⟨(v.symm u).val, by omega⟩
  | rem + 1, k, _, x => by
    classical
    let hkLt : k < n := by omega
    let i : Fin n := ⟨k, hkLt⟩; let (i₁, i₂, i₃) := refTriple i
    exact if hlt : i₁.val < k ∧ i₂.val < k ∧ i₃.val < k then
      let x₁ := x ⟨i₁.val, hlt.1⟩; let x₂ := x ⟨i₂.val, hlt.2.1⟩; let x₃ := x ⟨i₃.val, hlt.2.2⟩
      let di₁ := I.exactDist (v i) (v i₁); let di₂ := I.exactDist (v i) (v i₂)
      let T0 := torsionIntervalSet (torsionParamP ‖x₁ - x₂‖ ‖x₃ - x₂‖ ‖x₃ - x₁‖ di₂ di₁)
        (torsionParamQ ‖x₁ - x₂‖ ‖x₃ - x₂‖ ‖x₃ - x₁‖ di₂ di₁) (I.distInterval (v i) (v i₃))
      (sampler i T0).findSome? fun τ ↦
        let xk := torsionCirclePoint x₃ x₂ x₁ di₂ di₁ τ
        if ∀ j : Fin k, I.graph.Adj (v i) (v ⟨j.val, Nat.lt_trans j.isLt hkLt⟩) →
            ‖x j - xk‖ ∈ I.distInterval (v i) (v ⟨j.val, Nat.lt_trans j.isLt hkLt⟩) then
          ibpSearchAux I v refTriple sampler rem (k + 1) (by omega) (Fin.snoc x xk)
        else none
    else none

/-- Recursive interval Branch-and-Prune (`iBP`) search over vertex ordering `v : Fin n ≃ V`
starting from an initial 3-vertex embedding `xInit`. -/
noncomputable def ibpSearch (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V) (hn : 3 ≤ n)
    (xInit : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (refTriple : Fin n → Fin n × Fin n × Fin n)
    (sampler : Fin n → Set ℝ → List ℝ) : Option (V → EuclideanSpace ℝ (Fin 3)) :=
  ibpSearchAux I v refTriple sampler (n - 3) 3 (by omega) xInit

private lemma ibpSearchAux_sound {I : IDGPInstance V} {n : ℕ} {v : Fin n ≃ V}
    {refTriple : Fin n → Fin n × Fin n × Fin n} {sampler : Fin n → Set ℝ → List ℝ} :
    ∀ (rem k : ℕ) (hk : k + rem = n) (x : Fin k → Vec3) {xSol : V → Vec3},
      IsPartialRealization I v (by omega) x →
      ibpSearchAux I v refTriple sampler rem k hk x = some xSol → I.IsRealization xSol
  | 0, _, _, _, _, hPart, hRes => by
    simp only [ibpSearchAux, Option.some.injEq] at hRes
    exact hRes ▸ isRealization_of_partial_full (by omega) hPart
  | rem + 1, k, _, x, _, hPart, hRes => by
    classical
    simp only [ibpSearchAux] at hRes; split_ifs at hRes with hlt
    rcases exists_of_findSome?_eq_some hRes with ⟨τ, _, hBranch⟩
    split_ifs at hBranch with hFeas
    exact ibpSearchAux_sound rem (k + 1) _ _ (isPartialRealization_snoc hPart hFeas) hBranch

/-- End-to-end soundness of `ibpSearch`: whenever `ibpSearch` returns `some xSol` from a valid
initial 3-vertex realization `xInit`, `xSol` is a full Euclidean realization of `I`. -/
theorem ibpSearch_sound {I : IDGPInstance V} {n : ℕ} {v : Fin n ≃ V} {hn : 3 ≤ n}
    {xInit : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {refTriple : Fin n → Fin n × Fin n × Fin n} {sampler : Fin n → Set ℝ → List ℝ}
    {xSol : V → EuclideanSpace ℝ (Fin 3)}
    (hInit : ∀ a b : Fin 3,
      I.graph.Adj (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩)
        (v ⟨b.val, Nat.lt_of_lt_of_le b.isLt hn⟩) →
      ‖xInit a - xInit b‖ ∈ I.distInterval (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩)
        (v ⟨b.val, Nat.lt_of_lt_of_le b.isLt hn⟩))
    (hRes : ibpSearch I v hn xInit refTriple sampler = some xSol) :
    I.IsRealization xSol :=
  ibpSearchAux_sound (n - 3) 3 _ xInit hInit hRes

private noncomputable def itbpBranch (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V)
    (sampler : Fin n → Set ℝ → List ℝ) (prescribedT0 : Fin n → Option (Set ℝ))
    {k : ℕ} (hkLt : k < n) (x : Fin k → Vec3) :
    Fin n × Fin n × Fin n → (Vec3 → Option (V → Vec3)) → Option (V → Vec3)
  | (i₁, i₂, i₃), cont => by
    classical
    let i : Fin n := ⟨k, hkLt⟩
    exact if hlt : i₁.val < k ∧ i₂.val < k ∧ i₃.val < k then
      let x₁ := x ⟨i₁.val, hlt.1⟩; let x₂ := x ⟨i₂.val, hlt.2.1⟩; let x₃ := x ⟨i₃.val, hlt.2.2⟩
      let di₁ := I.exactDist (v i) (v i₁); let di₂ := I.exactDist (v i) (v i₂)
      let exL := extraPredList I v hkLt i₁ i₂ i₃
      let xExtra : Fin exL.length → Vec3 := fun ℓ ↦ x (exL[ℓ])
      let dExtra : Fin exL.length → Set ℝ := fun ℓ ↦
        I.distInterval (v i) (v ⟨(exL[ℓ]).val, Nat.lt_trans (exL[ℓ]).isLt hkLt⟩)
      if ¬ Collinear ℝ ({x₃, x₂, x₁} : Set Vec3) ∧ 0 < radialDist ‖x₁ - x₂‖ di₂ di₁ ∧
          ∀ ℓ : Fin exL.length, ¬ Collinear ℝ ({xExtra ℓ, x₂, x₁} : Set Vec3) then
        let Ti := itbpAngularSet x₁ x₂ x₃ di₁ di₂ (I.distInterval (v i) (v i₃))
          xExtra dExtra (prescribedT0 i)
        if Ti.Nonempty then
          (sampler i Ti).findSome? fun τ ↦ cont (torsionCirclePoint x₃ x₂ x₁ di₂ di₁ τ)
        else none
      else none
    else none

private noncomputable def itbpSearchAux (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V)
    (refTriple : Fin n → Fin n × Fin n × Fin n) (sampler : Fin n → Set ℝ → List ℝ)
    (prescribedT0 : Fin n → Option (Set ℝ)) :
    (rem k : ℕ) → (k + rem = n) → (Fin k → Vec3) → Option (V → Vec3)
  | 0, k, _, x => some fun u ↦ x ⟨(v.symm u).val, by omega⟩
  | rem + 1, k, _, x =>
    itbpBranch I v sampler prescribedT0 (by omega) x (refTriple ⟨k, by omega⟩) fun xk ↦
      itbpSearchAux I v refTriple sampler prescribedT0 rem (k + 1) (by omega) (Fin.snoc x xk)

/-- Recursive interval Torsion-Angle Branch-and-Prune (`iTBP`) search over `v : Fin n ≃ V` with
optional prescribed primary torsion intervals `prescribedT0`. -/
noncomputable def itbpSearch (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V) (hn : 3 ≤ n)
    (xInit : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (refTriple : Fin n → Fin n × Fin n × Fin n)
    (sampler : Fin n → Set ℝ → List ℝ)
    (prescribedT0 : Fin n → Option (Set ℝ)) : Option (V → EuclideanSpace ℝ (Fin 3)) :=
  itbpSearchAux I v refTriple sampler prescribedT0 (n - 3) 3 (by omega) xInit

/-- Recursive interval Angular Branch-and-Prune (`iABP`) search (`iTBP` with `prescribedT0 =
fun _ ↦ none`). -/
noncomputable def iabpSearch (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V) (hn : 3 ≤ n)
    (xInit : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (refTriple : Fin n → Fin n × Fin n × Fin n)
    (sampler : Fin n → Set ℝ → List ℝ) : Option (V → EuclideanSpace ℝ (Fin 3)) :=
  itbpSearch I v hn xInit refTriple sampler (fun _ ↦ none)

/-- `iABP` search equals `iTBP` search when all prescribed torsion sets are `none` (`NONE`). -/
@[simp]
theorem itbpSearch_none_eq_iabpSearch (I : IDGPInstance V) {n : ℕ} (v : Fin n ≃ V) (hn : 3 ≤ n)
    (xInit : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (refTriple : Fin n → Fin n × Fin n × Fin n)
    (sampler : Fin n → Set ℝ → List ℝ) :
    itbpSearch I v hn xInit refTriple sampler (fun _ ↦ none) =
      iabpSearch I v hn xInit refTriple sampler := by rfl

private lemma itbpSearchAux_extends {I : IDGPInstance V} {n : ℕ} {v : Fin n ≃ V}
    {refTriple : Fin n → Fin n × Fin n × Fin n} {sampler : Fin n → Set ℝ → List ℝ}
    {prescribedT0 : Fin n → Option (Set ℝ)} :
    ∀ (rem k : ℕ) (hk : k + rem = n) (x : Fin k → Vec3) {xSol : V → Vec3},
      itbpSearchAux I v refTriple sampler prescribedT0 rem k hk x = some xSol →
      ∀ j : Fin k, xSol (v ⟨j.val, by omega⟩) = x j
  | 0, _, _, _, _, hRes, j => by
    simp only [itbpSearchAux, Option.some.injEq] at hRes; subst hRes; ext; simp
  | rem + 1, k, _, x, _, hRes, j => by
    classical
    obtain ⟨i₁, i₂, i₃, hp⟩ : ∃ a b c, refTriple ⟨k, by omega⟩ = (a, b, c) := ⟨_, _, _, rfl⟩
    simp only [itbpSearchAux] at hRes; rw [hp] at hRes; dsimp only [itbpBranch] at hRes
    split_ifs at hRes with hlt hnd hne
    rcases exists_of_findSome?_eq_some hRes with ⟨τ, _, hBranch⟩
    simpa [Fin.snoc_castSucc] using
      itbpSearchAux_extends rem (k + 1) _ _ hBranch j.castSucc

private lemma itbpSearchAux_sound {I : IDGPInstance V} {n : ℕ} {v : Fin n ≃ V}
    {refTriple : Fin n → Fin n × Fin n × Fin n} {sampler : Fin n → Set ℝ → List ℝ}
    {prescribedT0 : Fin n → Option (Set ℝ)}
    (hRef : I.IsValidRefTriple v refTriple)
    (hSample : ∀ (i : Fin n) (T : Set ℝ), ∀ τ ∈ sampler i T, τ ∈ T)
    (hPrescribed : ∀ (i : Fin n) (S : Set ℝ), prescribedT0 i = some S → 3 ≤ i.val →
      S ⊆ I.primaryTorsionSet v refTriple i) :
    ∀ (rem k : ℕ) (hk : k + rem = n) (_hk3 : 3 ≤ k) (x : Fin k → Vec3) {xSol : V → Vec3},
      IsPartialRealization I v (by omega) x →
      itbpSearchAux I v refTriple sampler prescribedT0 rem k hk x = some xSol →
      I.IsRealization xSol ∧
        ∀ (i : Fin n) (S : Set ℝ), k ≤ i.val → prescribedT0 i = some S →
          S ⊆ Set.Ioc (-Real.pi) Real.pi →
          let (i₁, i₂, i₃) := refTriple i
          torsionAngle (xSol (v i₃)) (xSol (v i₂)) (xSol (v i₁)) (xSol (v i)) ∈ S
  | 0, _, _, _, _, _, hPart, hRes => by
    simp only [itbpSearchAux, Option.some.injEq] at hRes
    exact ⟨hRes ▸ isRealization_of_partial_full (by omega) hPart, fun _ _ hi _ _ ↦ by omega⟩
  | rem + 1, k, hk, hk3, x, xSol, hPart, hRes => by
    classical
    have hkLt : k < n := by omega
    set i : Fin n := ⟨k, hkLt⟩
    obtain ⟨i₁, i₂, i₃, hp⟩ : ∃ a b c, refTriple i = (a, b, c) :=
      ⟨(refTriple i).1, (refTriple i).2.1, (refTriple i).2.2, rfl⟩
    have hRefI := hRef i hk3; rw [hp] at hRefI
    rcases hRefI with ⟨hi₁, hi₂, hi₃, hAdj3, hEx2, hEx1, hClique⟩
    rw [IDGPInstance.isExactTriangleClique_iff] at hClique
    simp only [itbpSearchAux] at hRes; rw [hp] at hRes; dsimp only [itbpBranch] at hRes
    split_ifs at hRes with hlt hnd hne
    rcases hnd with ⟨hnc₃, hr, hncExtra⟩
    rcases exists_of_findSome?_eq_some hRes with ⟨τ, hτMemList, hBranch⟩
    set x₁ := x ⟨i₁.val, hlt.1⟩; set x₂ := x ⟨i₂.val, hlt.2.1⟩; set x₃ := x ⟨i₃.val, hlt.2.2⟩
    set di₁ := I.exactDist (v i) (v i₁); set di₂ := I.exactDist (v i) (v i₂)
    set di₃ := I.distInterval (v i) (v i₃); set exL := extraPredList I v hkLt i₁ i₂ i₃
    let xExtra : Fin exL.length → Vec3 := fun ℓ ↦ x (exL[ℓ])
    let dExtra : Fin exL.length → Set ℝ := fun ℓ ↦
      I.distInterval (v i) (v ⟨(exL[ℓ]).val, Nat.lt_trans (exL[ℓ]).isLt hkLt⟩)
    have hτMemTi : τ ∈ itbpAngularSet x₁ x₂ x₃ di₁ di₂ di₃ xExtra dExtra (prescribedT0 i) :=
      hSample i _ τ hτMemList
    have hi₁Eq : (⟨i₁.val, Nat.lt_trans hlt.1 hkLt⟩ : Fin n) = i₁ := Fin.ext rfl
    have hi₂Eq : (⟨i₂.val, Nat.lt_trans hlt.2.1 hkLt⟩ : Fin n) = i₂ := Fin.ext rfl
    have hi₃Eq : (⟨i₃.val, Nat.lt_trans hlt.2.2 hkLt⟩ : Fin n) = i₃ := Fin.ext rfl
    have hEdgeAdj : ∀ {a b : V}, s(a, b) ∈ I.exactEdges → I.graph.Adj a b := fun h ↦
      I.graph.mem_edgeSet.mp ((I.mem_exactEdges_iff _).mp h).1
    have hd₃₂ : ‖x₃ - x₂‖ = I.exactDist (v i₃) (v i₂) :=
      norm_eq_exactDist_of_exactEdge hClique.1 (by
        have hP := hPart ⟨i₃.val, hlt.2.2⟩ ⟨i₂.val, hlt.2.1⟩
          (by simpa [hi₃Eq, hi₂Eq] using hEdgeAdj hClique.1)
        simpa [x₃, x₂, hi₃Eq, hi₂Eq] using hP)
    have hd₃₁ : ‖x₃ - x₁‖ = I.exactDist (v i₃) (v i₁) :=
      norm_eq_exactDist_of_exactEdge hClique.2.1 (by
        have hP := hPart ⟨i₃.val, hlt.2.2⟩ ⟨i₁.val, hlt.1⟩
          (by simpa [hi₃Eq, hi₁Eq] using hEdgeAdj hClique.2.1)
        simpa [x₃, x₁, hi₃Eq, hi₁Eq] using hP)
    have hd₁₂ : ‖x₁ - x₂‖ = I.exactDist (v i₁) (v i₂) := by
      rw [norm_sub_rev, I.exactDist_symm]
      exact norm_eq_exactDist_of_exactEdge hClique.2.2.1 (by
        have hP := hPart ⟨i₂.val, hlt.2.1⟩ ⟨i₁.val, hlt.1⟩
          (by simpa [hi₂Eq, hi₁Eq] using hEdgeAdj hClique.2.2.1)
        simpa [x₂, x₁, hi₂Eq, hi₁Eq] using hP)
    have hT0Eq : torsionIntervalSet (torsionParamP ‖x₁ - x₂‖ ‖x₃ - x₂‖ ‖x₃ - x₁‖ di₂ di₁)
        (torsionParamQ ‖x₁ - x₂‖ ‖x₃ - x₂‖ ‖x₃ - x₁‖ di₂ di₁) di₃ =
        I.primaryTorsionSet v refTriple i := by
      simp only [IDGPInstance.primaryTorsionSet, hp, hd₁₂, hd₃₂, hd₃₁, di₁, di₂, di₃]
    have hτMemMulti : τ ∈ multiShellAngularSet x₁ x₂ x₃ di₁ di₂ di₃ xExtra dExtra := by
      cases hP : prescribedT0 i with
      | none => simpa [hP] using hτMemTi
      | some S =>
        rw [hP, itbpAngularSet_some] at hτMemTi
        rw [multiShellAngularSet_def, hT0Eq]; exact ⟨hPrescribed i S hP hk3 hτMemTi.1, hτMemTi.2⟩
    have hdi₁Pos : 0 ≤ di₁ := (I.exactDist_pos (hEdgeAdj hEx1)).le
    have hdi₂Pos : 0 ≤ di₂ := (I.exactDist_pos (hEdgeAdj hEx2)).le
    set xk := torsionCirclePoint x₃ x₂ x₁ di₂ di₁ τ
    have hxkMem : xk ∈ Metric.sphere x₁ di₁ ∩ Metric.sphere x₂ di₂ ∩ sphericalShell x₃ di₃ ∩
        (⋂ ℓ : Fin exL.length, sphericalShell (xExtra ℓ) (dExtra ℓ)) := by
      rw [sphere_inter_multiShell_eq hnc₃ hncExtra hdi₁Pos hdi₂Pos hr]; exact ⟨τ, hτMemMulti, rfl⟩
    rcases hxkMem with ⟨⟨⟨hxk1, hxk2⟩, hxk3⟩, hxkExtra⟩
    have hFeas : ∀ j : Fin k, I.graph.Adj (v i) (v ⟨j.val, Nat.lt_trans j.isLt hkLt⟩) →
        ‖x j - xk‖ ∈ I.distInterval (v i) (v ⟨j.val, Nat.lt_trans j.isLt hkLt⟩) := by
      intro j hAdjJ; rw [norm_sub_rev]
      by_cases hj1 : j.val = i₁.val
      · have hjEq : j = ⟨i₁.val, hlt.1⟩ := Fin.ext hj1; subst hjEq
        have hEqD : ‖xk - x₁‖ = di₁ := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hxk1
        rw [show (⟨i₁.val, Nat.lt_trans hlt.1 hkLt⟩ : Fin n) = i₁ from Fin.ext rfl,
          show x ⟨i₁.val, hlt.1⟩ = x₁ from rfl, hEqD, IDGPInstance.mem_distInterval_iff]
        dsimp only [di₁]; rw [IDGPInstance.exactDist_def]
        exact ⟨le_rfl, ((I.mem_exactEdges_iff _).mp hEx1).2 ▸ le_rfl⟩
      · by_cases hj2 : j.val = i₂.val
        · have hjEq : j = ⟨i₂.val, hlt.2.1⟩ := Fin.ext hj2; subst hjEq
          have hEqD : ‖xk - x₂‖ = di₂ := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hxk2
          rw [show (⟨i₂.val, Nat.lt_trans hlt.2.1 hkLt⟩ : Fin n) = i₂ from Fin.ext rfl,
            show x ⟨i₂.val, hlt.2.1⟩ = x₂ from rfl, hEqD, IDGPInstance.mem_distInterval_iff]
          dsimp only [di₂]; rw [IDGPInstance.exactDist_def]
          exact ⟨le_rfl, ((I.mem_exactEdges_iff _).mp hEx2).2 ▸ le_rfl⟩
        · by_cases hj3 : j.val = i₃.val
          · have hjEq : j = ⟨i₃.val, hlt.2.2⟩ := Fin.ext hj3; subst hjEq
            rw [show (⟨i₃.val, Nat.lt_trans hlt.2.2 hkLt⟩ : Fin n) = i₃ from Fin.ext rfl]
            exact (mem_sphericalShell_iff x₃ xk di₃).mp hxk3
          · have hjMem : j ∈ exL := mem_extraPredList_iff.mpr ⟨hAdjJ, hj1, hj2, hj3⟩
            rcases List.mem_iff_getElem.mp hjMem with ⟨ℓ, hℓLt, hℓ⟩
            simpa [xExtra, dExtra, hℓ] using
              (mem_sphericalShell_iff (xExtra ⟨ℓ, hℓLt⟩) xk (dExtra ⟨ℓ, hℓLt⟩)).mp
                (Set.mem_iInter.mp hxkExtra ⟨ℓ, hℓLt⟩)
    rcases itbpSearchAux_sound hRef hSample hPrescribed rem (k + 1) (by omega) (by omega)
      (Fin.snoc x xk) (isPartialRealization_snoc hPart hFeas) hBranch with ⟨hReal, hTail⟩
    refine ⟨hReal, fun i' S hi' hPS hSIoc ↦ ?_⟩
    rcases eq_or_lt_of_le hi' with hEqK | hGtK
    · have hi'Eq : i' = i := Fin.ext hEqK.symm; subst hi'Eq
      have hExt := itbpSearchAux_extends rem (k + 1) _ (Fin.snoc x xk) hBranch
      have hExtCast : ∀ (j : Fin k), xSol (v ⟨j.val, Nat.lt_trans j.isLt hkLt⟩) = x j :=
        fun j ↦ by
          have hj := hExt (Fin.castSucc j)
          rw [Fin.snoc_castSucc] at hj
          exact hj
      have hxK : xSol (v i) = xk := by simpa [i, Fin.snoc_last] using hExt (Fin.last k)
      have hx1 : xSol (v i₁) = x₁ := by
        simpa [hi₁Eq, x₁] using hExtCast ⟨i₁.val, hlt.1⟩
      have hx2 : xSol (v i₂) = x₂ := by
        simpa [hi₂Eq, x₂] using hExtCast ⟨i₂.val, hlt.2.1⟩
      have hx3 : xSol (v i₃) = x₃ := by
        simpa [hi₃Eq, x₃] using hExtCast ⟨i₃.val, hlt.2.2⟩
      rw [hp]; dsimp only; rw [hx3, hx2, hx1, hxK]
      rw [hPS, itbpAngularSet_some] at hτMemTi
      rw [torsionAngle_torsionCirclePoint hnc₃ hr (hSIoc hτMemTi.1)]; exact hτMemTi.1
    · exact hTail i' S (Nat.succ_le_of_lt hGtK) hPS hSIoc

/-- End-to-end soundness of `itbpSearch`: whenever `itbpSearch` returns `some xSol` on an `iDDGP`
reference assignment `hRef` with valid samplers and prescribed torsion subsets `S ⊆ 𝒯_i^0`, `xSol`
is a full Euclidean realization of `I` and satisfies every prescribed torsion constraint `S ⊆
(-π, π]`. -/
theorem itbpSearch_sound {I : IDGPInstance V} {n : ℕ} {v : Fin n ≃ V} {hn : 3 ≤ n}
    {xInit : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {refTriple : Fin n → Fin n × Fin n × Fin n} {sampler : Fin n → Set ℝ → List ℝ}
    {prescribedT0 : Fin n → Option (Set ℝ)} {xSol : V → EuclideanSpace ℝ (Fin 3)}
    (hInit : ∀ a b : Fin 3,
      I.graph.Adj (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩)
        (v ⟨b.val, Nat.lt_of_lt_of_le b.isLt hn⟩) →
      ‖xInit a - xInit b‖ ∈ I.distInterval (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩)
        (v ⟨b.val, Nat.lt_of_lt_of_le b.isLt hn⟩))
    (hRef : I.IsValidRefTriple v refTriple)
    (hSample : ∀ (i : Fin n) (T : Set ℝ), ∀ τ ∈ sampler i T, τ ∈ T)
    (hPrescribed : ∀ (i : Fin n) (S : Set ℝ), prescribedT0 i = some S → 3 ≤ i.val →
      S ⊆ I.primaryTorsionSet v refTriple i)
    (hRes : itbpSearch I v hn xInit refTriple sampler prescribedT0 = some xSol) :
    I.IsRealization xSol ∧
      ∀ (i : Fin n) (S : Set ℝ), 3 ≤ i.val → prescribedT0 i = some S →
        S ⊆ Set.Ioc (-Real.pi) Real.pi →
        let (i₁, i₂, i₃) := refTriple i
        torsionAngle (xSol (v i₃)) (xSol (v i₂)) (xSol (v i₁)) (xSol (v i)) ∈ S :=
  itbpSearchAux_sound hRef hSample hPrescribed (n - 3) 3 _ le_rfl xInit hInit hRes

/-- End-to-end soundness of `iabpSearch`: whenever `iabpSearch` returns `some xSol` on an `iDDGP`
reference assignment `hRef` with valid samplers, `xSol` is a full Euclidean realization of `I`. -/
theorem iabpSearch_sound {I : IDGPInstance V} {n : ℕ} {v : Fin n ≃ V} {hn : 3 ≤ n}
    {xInit : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {refTriple : Fin n → Fin n × Fin n × Fin n} {sampler : Fin n → Set ℝ → List ℝ}
    {xSol : V → EuclideanSpace ℝ (Fin 3)}
    (hInit : ∀ a b : Fin 3,
      I.graph.Adj (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩)
        (v ⟨b.val, Nat.lt_of_lt_of_le b.isLt hn⟩) →
      ‖xInit a - xInit b‖ ∈ I.distInterval (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩)
        (v ⟨b.val, Nat.lt_of_lt_of_le b.isLt hn⟩))
    (hRef : I.IsValidRefTriple v refTriple)
    (hSample : ∀ (i : Fin n) (T : Set ℝ), ∀ τ ∈ sampler i T, τ ∈ T)
    (hRes : iabpSearch I v hn xInit refTriple sampler = some xSol) :
    I.IsRealization xSol :=
  (itbpSearch_sound hInit hRef hSample (fun _ _ h ↦ by cases h) hRes).1

private noncomputable def witnessTorsionSampler {n : ℕ} (v : Fin n ≃ V)
    (refTriple : Fin n → Fin n × Fin n × Fin n) (xStar : V → Vec3)
    (i : Fin n) (T : Set ℝ) : List ℝ := by
  classical
  let (i₁, i₂, i₃) := refTriple i
  let τStar := torsionAngle (xStar (v i₃)) (xStar (v i₂)) (xStar (v i₁)) (xStar (v i))
  exact if τStar ∈ T then [τStar] else []

private lemma witnessTorsionSampler_mem {n : ℕ} (v : Fin n ≃ V)
    (refTriple : Fin n → Fin n × Fin n × Fin n) (xStar : V → Vec3)
    (i : Fin n) (T : Set ℝ) : ∀ τ ∈ witnessTorsionSampler v refTriple xStar i T, τ ∈ T := by
  classical
  intro τ hτ
  simp only [witnessTorsionSampler] at hτ
  rcases refTriple i with ⟨i₁, i₂, i₃⟩
  split_ifs at hτ with hMem
  · rwa [List.mem_singleton.mp hτ]
  · simp at hτ

private lemma itbpSearchAux_eq_some_of_realization {I : IDGPInstance V} {n : ℕ} {v : Fin n ≃ V}
    {refTriple : Fin n → Fin n × Fin n × Fin n} {prescribedT0 : Fin n → Option (Set ℝ)}
    {xStar : V → Vec3}
    (hReal : I.IsRealization xStar) (hRef : I.IsValidRefTriple v refTriple)
    (hPrescribedReal : ∀ (i : Fin n) (S : Set ℝ), prescribedT0 i = some S → 3 ≤ i.val →
      let (i₁, i₂, i₃) := refTriple i
      torsionAngle (xStar (v i₃)) (xStar (v i₂)) (xStar (v i₁)) (xStar (v i)) ∈ S)
    (hGen : ∀ i : Fin n, 3 ≤ i.val →
      let (i₁, i₂, i₃) := refTriple i
      ¬ Collinear ℝ ({xStar (v i₃), xStar (v i₂), xStar (v i₁)} : Set Vec3) ∧
        ¬ Collinear ℝ ({xStar (v i₂), xStar (v i₁), xStar (v i)} : Set Vec3) ∧
        ∀ j : Fin n, j < i → I.graph.Adj (v i) (v j) →
          j ≠ i₁ → j ≠ i₂ → j ≠ i₃ →
          ¬ Collinear ℝ ({xStar (v j), xStar (v i₂), xStar (v i₁)} : Set Vec3)) :
    ∀ (rem k : ℕ) (hk : k + rem = n) (_hk3 : 3 ≤ k) (x : Fin k → Vec3),
      (∀ j : Fin k, x j = xStar (v ⟨j.val, by omega⟩)) →
      itbpSearchAux I v refTriple (witnessTorsionSampler v refTriple xStar)
        prescribedT0 rem k hk x = some xStar
  | 0, k, hk, _, x, hxEq => by
    simp only [itbpSearchAux, Option.some.injEq]; funext u
    have h := hxEq ⟨(v.symm u).val, by omega⟩
    simpa [show (⟨(v.symm u).val, by omega⟩ : Fin n) = v.symm u from Fin.ext rfl] using h
  | rem + 1, k, hk, hk3, x, hxEq => by
    classical
    have hkLt : k < n := by omega
    set i : Fin n := ⟨k, hkLt⟩
    obtain ⟨i₁, i₂, i₃, hp⟩ : ∃ a b c, refTriple i = (a, b, c) :=
      ⟨(refTriple i).1, (refTriple i).2.1, (refTriple i).2.2, rfl⟩
    have hRefI := hRef i hk3; have hGenI := hGen i hk3; rw [hp] at hRefI hGenI
    rcases hRefI with ⟨hi₁, hi₂, hi₃, hN3, hEx2, hEx1, _⟩; rcases hGenI with ⟨hnc₃, hncI, hncJ⟩
    have hAdj3 : I.graph.Adj (v i) (v i₃) := ((I.mem_neighbors_iff (v i₃) (v i)).mp hN3).symm
    have hEdgeReal : ∀ {a b : V}, I.graph.Adj a b → ‖xStar a - xStar b‖ ∈ I.distInterval a b :=
      fun h ↦ (I.mem_distInterval_iff _ _ _).mpr ((I.isRealization_iff _).mp hReal h)
    have hlt : i₁.val < k ∧ i₂.val < k ∧ i₃.val < k := ⟨hi₁, hi₂, hi₃⟩
    have hx₁ : x ⟨i₁.val, hlt.1⟩ = xStar (v i₁) := by simpa [Fin.ext_iff] using hxEq ⟨i₁.val, hlt.1⟩
    have hx₂ : x ⟨i₂.val, hlt.2.1⟩ = xStar (v i₂) := by
      simpa [Fin.ext_iff] using hxEq ⟨i₂.val, hlt.2.1⟩
    have hx₃ : x ⟨i₃.val, hlt.2.2⟩ = xStar (v i₃) := by
      simpa [Fin.ext_iff] using hxEq ⟨i₃.val, hlt.2.2⟩
    have hdi₁Eq : I.exactDist (v i) (v i₁) = ‖xStar (v i) - xStar (v i₁)‖ :=
      (norm_eq_exactDist_of_exactEdge hEx1
        (hEdgeReal (I.graph.mem_edgeSet.mp ((I.mem_exactEdges_iff _).mp hEx1).1))).symm
    have hdi₂Eq : I.exactDist (v i) (v i₂) = ‖xStar (v i) - xStar (v i₂)‖ :=
      (norm_eq_exactDist_of_exactEdge hEx2
        (hEdgeReal (I.graph.mem_edgeSet.mp ((I.mem_exactEdges_iff _).mp hEx2).1))).symm
    have hr : 0 < radialDist ‖xStar (v i₁) - xStar (v i₂)‖
        (I.exactDist (v i) (v i₂)) (I.exactDist (v i) (v i₁)) := by
      rw [hdi₁Eq, hdi₂Eq]
      exact (radialDist_norm_pos_iff_not_collinear (ne₂₃_of_not_collinear hnc₃).symm
        (xStar (v i))).mpr hncI
    set exL := extraPredList I v hkLt i₁ i₂ i₃
    let xExtra : Fin exL.length → Vec3 := fun ℓ ↦ x (exL[ℓ])
    let dExtra : Fin exL.length → Set ℝ := fun ℓ ↦
      I.distInterval (v i) (v ⟨(exL[ℓ]).val, Nat.lt_trans (exL[ℓ]).isLt hkLt⟩)
    have hncExtra : ∀ ℓ : Fin exL.length,
        ¬ Collinear ℝ ({xExtra ℓ, x ⟨i₂.val, hlt.2.1⟩, x ⟨i₁.val, hlt.1⟩} : Set Vec3) := by
      intro ℓ; have hMem := mem_extraPredList_iff.mp (List.getElem_mem ℓ.isLt)
      let jFin : Fin n := ⟨(exL[ℓ]).val, Nat.lt_trans (exL[ℓ]).isLt hkLt⟩
      rw [show xExtra ℓ = xStar (v jFin) from hxEq (exL[ℓ]), hx₂, hx₁]
      exact hncJ jFin (exL[ℓ]).isLt hMem.1 (fun h ↦ hMem.2.1 (congrArg Fin.val h))
        (fun h ↦ hMem.2.2.1 (congrArg Fin.val h)) (fun h ↦ hMem.2.2.2 (congrArg Fin.val h))
    set τStar := torsionAngle (xStar (v i₃)) (xStar (v i₂)) (xStar (v i₁)) (xStar (v i))
    have hxkEq : torsionCirclePoint (xStar (v i₃)) (xStar (v i₂)) (xStar (v i₁))
        (I.exactDist (v i) (v i₂)) (I.exactDist (v i) (v i₁)) τStar = xStar (v i) := by
      rw [hdi₁Eq, hdi₂Eq]; exact torsionCirclePoint_torsionAngle hnc₃ (xStar (v i))
    have hxStarMem : xStar (v i) ∈
        Metric.sphere (xStar (v i₁)) (I.exactDist (v i) (v i₁)) ∩
          Metric.sphere (xStar (v i₂)) (I.exactDist (v i) (v i₂)) ∩
          sphericalShell (xStar (v i₃)) (I.distInterval (v i) (v i₃)) ∩
          ⋂ ℓ : Fin exL.length, sphericalShell (xExtra ℓ) (dExtra ℓ) := by
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Set.mem_iInter.mpr fun ℓ ↦ ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, hdi₁Eq]
      · rw [Metric.mem_sphere, dist_eq_norm, hdi₂Eq]
      · rw [mem_sphericalShell_iff]; exact hEdgeReal hAdj3
      · have hMem := mem_extraPredList_iff.mp (List.getElem_mem ℓ.isLt)
        rw [mem_sphericalShell_iff, show xExtra ℓ = xStar (v ⟨(exL[ℓ]).val,
          Nat.lt_trans (exL[ℓ]).isLt hkLt⟩) from hxEq (exL[ℓ])]
        exact hEdgeReal hMem.1
    have hncExtra' : ∀ ℓ : Fin exL.length,
        ¬ Collinear ℝ ({xExtra ℓ, xStar (v i₂), xStar (v i₁)} : Set Vec3) := fun ℓ ↦ by
      simpa [hx₂, hx₁] using hncExtra ℓ
    have hdi₁Pos : 0 ≤ I.exactDist (v i) (v i₁) := by rw [hdi₁Eq]; exact norm_nonneg _
    have hdi₂Pos : 0 ≤ I.exactDist (v i) (v i₂) := by rw [hdi₂Eq]; exact norm_nonneg _
    rw [sphere_inter_multiShell_eq hnc₃ hncExtra' hdi₁Pos hdi₂Pos hr,
      ← torsionCirclePoint_image_multiShellAngularSet_inter_Ioc] at hxStarMem
    rcases hxStarMem with ⟨τ', ⟨hτ'Multi, hτ'Ioc⟩, hτ'Eq⟩
    have hτEq : τ' = τStar := injOn_torsionCirclePoint_Ioc hnc₃ hr hτ'Ioc
      (torsionAngle_mem_Ioc _ _ _ _) (hτ'Eq.trans hxkEq.symm)
    have hnd : ¬ Collinear ℝ ({x ⟨i₃.val, hlt.2.2⟩, x ⟨i₂.val, hlt.2.1⟩,
          x ⟨i₁.val, hlt.1⟩} : Set Vec3) ∧
        0 < radialDist ‖x ⟨i₁.val, hlt.1⟩ - x ⟨i₂.val, hlt.2.1⟩‖
          (I.exactDist (v i) (v i₂)) (I.exactDist (v i) (v i₁)) ∧
        ∀ ℓ : Fin exL.length,
          ¬ Collinear ℝ ({xExtra ℓ, x ⟨i₂.val, hlt.2.1⟩, x ⟨i₁.val, hlt.1⟩} : Set Vec3) :=
      ⟨by rwa [hx₃, hx₂, hx₁], by rwa [hx₁, hx₂], hncExtra⟩
    have hτMemMulti : τStar ∈ multiShellAngularSet (x ⟨i₁.val, hlt.1⟩) (x ⟨i₂.val, hlt.2.1⟩)
        (x ⟨i₃.val, hlt.2.2⟩) (I.exactDist (v i) (v i₁)) (I.exactDist (v i) (v i₂))
        (I.distInterval (v i) (v i₃)) xExtra dExtra := by
      simpa [hx₁, hx₂, hx₃, ← hτEq] using hτ'Multi
    have hτMemTi : τStar ∈ itbpAngularSet (x ⟨i₁.val, hlt.1⟩) (x ⟨i₂.val, hlt.2.1⟩)
        (x ⟨i₃.val, hlt.2.2⟩) (I.exactDist (v i) (v i₁)) (I.exactDist (v i) (v i₂))
        (I.distInterval (v i) (v i₃)) xExtra dExtra (prescribedT0 i) := by
      cases hP : prescribedT0 i with
      | none => simpa [hP, itbpAngularSet_none] using hτMemMulti
      | some S =>
        have hS := hPrescribedReal i S hP hk3; rw [hp] at hS
        rw [itbpAngularSet_some]
        exact ⟨hS, (multiShellAngularSet_def _ _ _ _ _ _ _ _ ▸ hτMemMulti).2⟩
    simp only [itbpSearchAux]; rw [hp]; dsimp only [itbpBranch]
    split_ifs with hne'
    · have hSampEq : witnessTorsionSampler v refTriple xStar i
          (itbpAngularSet (x ⟨i₁.val, hlt.1⟩) (x ⟨i₂.val, hlt.2.1⟩) (x ⟨i₃.val, hlt.2.2⟩)
            (I.exactDist (v i) (v i₁)) (I.exactDist (v i) (v i₂))
            (I.distInterval (v i) (v i₃)) xExtra dExtra (prescribedT0 i)) = [τStar] := by
        simp only [witnessTorsionSampler, hp]
        split_ifs with hMem
        · rfl
        · exact (hMem hτMemTi).elim
      have hSnocEq : ∀ j : Fin (k + 1),
          Fin.snoc (α := fun _ ↦ Vec3) x (torsionCirclePoint (x ⟨i₃.val, hlt.2.2⟩)
            (x ⟨i₂.val, hlt.2.1⟩) (x ⟨i₁.val, hlt.1⟩) (I.exactDist (v i) (v i₂))
            (I.exactDist (v i) (v i₁)) τStar) j = xStar (v ⟨j.val, by omega⟩) := by
        refine Fin.lastCases ?_ (fun j' ↦ ?_)
        · simp only [Fin.snoc_last, Fin.val_last, hx₃, hx₂, hx₁, hxkEq]; rfl
        · rw [Fin.snoc_castSucc]; exact hxEq j'
      rw [hSampEq, List.findSome?_cons,
        itbpSearchAux_eq_some_of_realization hReal hRef hPrescribedReal hGen rem (k + 1) _
          (by omega) _ hSnocEq]
    · exact (hne' ⟨τStar, hτMemTi⟩).elim

/-- Completeness and non-vacuity of `itbpSearch`: for every realization `xStar` satisfying the
prescribed torsion constraints and non-collinear reference planes along `refTriple`, there exists
a valid sampler under which `itbpSearch` recovers `some xStar`. -/
theorem itbpSearch_eq_some_of_realization {I : IDGPInstance V} {n : ℕ} {v : Fin n ≃ V}
    {hn : 3 ≤ n} {refTriple : Fin n → Fin n × Fin n × Fin n}
    {prescribedT0 : Fin n → Option (Set ℝ)} {xStar : V → EuclideanSpace ℝ (Fin 3)}
    (hReal : I.IsRealization xStar) (hRef : I.IsValidRefTriple v refTriple)
    (hPrescribedReal : ∀ (i : Fin n) (S : Set ℝ), prescribedT0 i = some S → 3 ≤ i.val →
      let (i₁, i₂, i₃) := refTriple i
      torsionAngle (xStar (v i₃)) (xStar (v i₂)) (xStar (v i₁)) (xStar (v i)) ∈ S)
    (hGen : ∀ i : Fin n, 3 ≤ i.val →
      let (i₁, i₂, i₃) := refTriple i
      ¬ Collinear ℝ ({xStar (v i₃), xStar (v i₂), xStar (v i₁)} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ¬ Collinear ℝ ({xStar (v i₂), xStar (v i₁), xStar (v i)} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ∀ j : Fin n, j < i → I.graph.Adj (v i) (v j) →
          j ≠ i₁ → j ≠ i₂ → j ≠ i₃ →
          ¬ Collinear ℝ ({xStar (v j), xStar (v i₂), xStar (v i₁)} :
            Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ sampler : Fin n → Set ℝ → List ℝ,
      (∀ (i : Fin n) (T : Set ℝ), ∀ τ ∈ sampler i T, τ ∈ T) ∧
        itbpSearch I v hn (fun a ↦ xStar (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩))
          refTriple sampler prescribedT0 = some xStar :=
  ⟨witnessTorsionSampler v refTriple xStar, witnessTorsionSampler_mem v refTriple xStar,
    itbpSearchAux_eq_some_of_realization hReal hRef hPrescribedReal hGen (n - 3) 3 _ le_rfl
      (fun a ↦ xStar (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩)) (fun _ ↦ rfl)⟩

/-- Completeness and non-vacuity of `iabpSearch`: for every realization `xStar` of `I` whose
reference planes along `refTriple` are non-collinear, there exists a valid single-point sampler
under which `iabpSearch` succeeds and recovers `some xStar`. -/
theorem iabpSearch_eq_some_of_realization {I : IDGPInstance V} {n : ℕ} {v : Fin n ≃ V}
    {hn : 3 ≤ n} {refTriple : Fin n → Fin n × Fin n × Fin n}
    {xStar : V → EuclideanSpace ℝ (Fin 3)}
    (hReal : I.IsRealization xStar) (hRef : I.IsValidRefTriple v refTriple)
    (hGen : ∀ i : Fin n, 3 ≤ i.val →
      let (i₁, i₂, i₃) := refTriple i
      ¬ Collinear ℝ ({xStar (v i₃), xStar (v i₂), xStar (v i₁)} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ¬ Collinear ℝ ({xStar (v i₂), xStar (v i₁), xStar (v i)} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ∀ j : Fin n, j < i → I.graph.Adj (v i) (v j) →
          j ≠ i₁ → j ≠ i₂ → j ≠ i₃ →
          ¬ Collinear ℝ ({xStar (v j), xStar (v i₂), xStar (v i₁)} :
            Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ sampler : Fin n → Set ℝ → List ℝ,
      (∀ (i : Fin n) (T : Set ℝ), ∀ τ ∈ sampler i T, τ ∈ T) ∧
        iabpSearch I v hn (fun a ↦ xStar (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩))
          refTriple sampler = some xStar :=
  itbpSearch_eq_some_of_realization hReal hRef (fun _ _ h ↦ by cases h) hGen

private lemma ibpSearchAux_eq_some_of_realization {I : IDGPInstance V} {n : ℕ} {v : Fin n ≃ V}
    {refTriple : Fin n → Fin n × Fin n × Fin n} {xStar : V → Vec3}
    (hReal : I.IsRealization xStar) (hRef : I.IsValidRefTriple v refTriple)
    (hGen : ∀ i : Fin n, 3 ≤ i.val →
      let (i₁, i₂, i₃) := refTriple i
      ¬ Collinear ℝ ({xStar (v i₃), xStar (v i₂), xStar (v i₁)} : Set Vec3) ∧
        ¬ Collinear ℝ ({xStar (v i₂), xStar (v i₁), xStar (v i)} : Set Vec3)) :
    ∀ (rem k : ℕ) (hk : k + rem = n) (_hk3 : 3 ≤ k) (x : Fin k → Vec3),
      (∀ j : Fin k, x j = xStar (v ⟨j.val, by omega⟩)) →
      ibpSearchAux I v refTriple (witnessTorsionSampler v refTriple xStar) rem k hk x = some xStar
  | 0, k, hk, _, x, hxEq => by
    simp only [ibpSearchAux, Option.some.injEq]; funext u
    have h := hxEq ⟨(v.symm u).val, by omega⟩
    simpa [show (⟨(v.symm u).val, by omega⟩ : Fin n) = v.symm u from Fin.ext rfl] using h
  | rem + 1, k, hk, hk3, x, hxEq => by
    classical
    have hkLt : k < n := by omega
    set i : Fin n := ⟨k, hkLt⟩
    obtain ⟨i₁, i₂, i₃, hp⟩ : ∃ a b c, refTriple i = (a, b, c) :=
      ⟨(refTriple i).1, (refTriple i).2.1, (refTriple i).2.2, rfl⟩
    have hRefI := hRef i hk3; have hGenI := hGen i hk3; rw [hp] at hRefI hGenI
    rcases hRefI with ⟨hi₁, hi₂, hi₃, hN3, hEx2, hEx1, _⟩; rcases hGenI with ⟨hnc₃, hncI⟩
    have hAdj3 : I.graph.Adj (v i) (v i₃) := ((I.mem_neighbors_iff (v i₃) (v i)).mp hN3).symm
    have hEdgeReal : ∀ {a b : V}, I.graph.Adj a b → ‖xStar a - xStar b‖ ∈ I.distInterval a b :=
      fun h ↦ (I.mem_distInterval_iff _ _ _).mpr ((I.isRealization_iff _).mp hReal h)
    have hlt : i₁.val < k ∧ i₂.val < k ∧ i₃.val < k := ⟨hi₁, hi₂, hi₃⟩
    have hx₁ : x ⟨i₁.val, hlt.1⟩ = xStar (v i₁) := by simpa [Fin.ext_iff] using hxEq ⟨i₁.val, hlt.1⟩
    have hx₂ : x ⟨i₂.val, hlt.2.1⟩ = xStar (v i₂) := by
      simpa [Fin.ext_iff] using hxEq ⟨i₂.val, hlt.2.1⟩
    have hx₃ : x ⟨i₃.val, hlt.2.2⟩ = xStar (v i₃) := by
      simpa [Fin.ext_iff] using hxEq ⟨i₃.val, hlt.2.2⟩
    have hdi₁Eq : I.exactDist (v i) (v i₁) = ‖xStar (v i) - xStar (v i₁)‖ :=
      (norm_eq_exactDist_of_exactEdge hEx1
        (hEdgeReal (I.graph.mem_edgeSet.mp ((I.mem_exactEdges_iff _).mp hEx1).1))).symm
    have hdi₂Eq : I.exactDist (v i) (v i₂) = ‖xStar (v i) - xStar (v i₂)‖ :=
      (norm_eq_exactDist_of_exactEdge hEx2
        (hEdgeReal (I.graph.mem_edgeSet.mp ((I.mem_exactEdges_iff _).mp hEx2).1))).symm
    have hr : 0 < radialDist ‖xStar (v i₁) - xStar (v i₂)‖
        (I.exactDist (v i) (v i₂)) (I.exactDist (v i) (v i₁)) := by
      rw [hdi₁Eq, hdi₂Eq]
      exact (radialDist_norm_pos_iff_not_collinear (ne₂₃_of_not_collinear hnc₃).symm
        (xStar (v i))).mpr hncI
    set τStar := torsionAngle (xStar (v i₃)) (xStar (v i₂)) (xStar (v i₁)) (xStar (v i))
    have hxkEq : torsionCirclePoint (xStar (v i₃)) (xStar (v i₂)) (xStar (v i₁))
        (I.exactDist (v i) (v i₂)) (I.exactDist (v i) (v i₁)) τStar = xStar (v i) := by
      rw [hdi₁Eq, hdi₂Eq]; exact torsionCirclePoint_torsionAngle hnc₃ (xStar (v i))
    have hxStarMem : xStar (v i) ∈
        Metric.sphere (xStar (v i₁)) (I.exactDist (v i) (v i₁)) ∩
          Metric.sphere (xStar (v i₂)) (I.exactDist (v i) (v i₂)) ∩
          sphericalShell (xStar (v i₃)) (I.distInterval (v i) (v i₃)) := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, hdi₁Eq]
      · rw [Metric.mem_sphere, dist_eq_norm, hdi₂Eq]
      · rw [mem_sphericalShell_iff]; exact hEdgeReal hAdj3
    have hdi₁Pos : 0 ≤ I.exactDist (v i) (v i₁) := by rw [hdi₁Eq]; exact norm_nonneg _
    have hdi₂Pos : 0 ≤ I.exactDist (v i) (v i₂) := by rw [hdi₂Eq]; exact norm_nonneg _
    rw [sphere_inter_sphere_inter_shell_eq hnc₃ hdi₂Pos hdi₁Pos hr,
      ← torsionCirclePoint_image_torsionIntervalSet_inter_Ioc] at hxStarMem
    rcases hxStarMem with ⟨τ', ⟨hτ'T0, hτ'Ioc⟩, hτ'Eq⟩
    have hτEq : τ' = τStar := injOn_torsionCirclePoint_Ioc hnc₃ hr hτ'Ioc
      (torsionAngle_mem_Ioc _ _ _ _) (hτ'Eq.trans hxkEq.symm)
    have hτMemT0 : τStar ∈ torsionIntervalSet
        (torsionParamP ‖x ⟨i₁.val, hlt.1⟩ - x ⟨i₂.val, hlt.2.1⟩‖
          ‖x ⟨i₃.val, hlt.2.2⟩ - x ⟨i₂.val, hlt.2.1⟩‖
          ‖x ⟨i₃.val, hlt.2.2⟩ - x ⟨i₁.val, hlt.1⟩‖
          (I.exactDist (v i) (v i₂)) (I.exactDist (v i) (v i₁)))
        (torsionParamQ ‖x ⟨i₁.val, hlt.1⟩ - x ⟨i₂.val, hlt.2.1⟩‖
          ‖x ⟨i₃.val, hlt.2.2⟩ - x ⟨i₂.val, hlt.2.1⟩‖
          ‖x ⟨i₃.val, hlt.2.2⟩ - x ⟨i₁.val, hlt.1⟩‖
          (I.exactDist (v i) (v i₂)) (I.exactDist (v i) (v i₁)))
        (I.distInterval (v i) (v i₃)) := by
      simpa [hx₁, hx₂, hx₃, ← hτEq] using hτ'T0
    simp only [ibpSearchAux]
    rw [show refTriple ⟨k, hkLt⟩ = (i₁, i₂, i₃) from hp]; dsimp only
    split_ifs
    have hSampEq : witnessTorsionSampler v refTriple xStar i
        (torsionIntervalSet
          (torsionParamP ‖x ⟨i₁.val, hlt.1⟩ - x ⟨i₂.val, hlt.2.1⟩‖
            ‖x ⟨i₃.val, hlt.2.2⟩ - x ⟨i₂.val, hlt.2.1⟩‖
            ‖x ⟨i₃.val, hlt.2.2⟩ - x ⟨i₁.val, hlt.1⟩‖
            (I.exactDist (v i) (v i₂)) (I.exactDist (v i) (v i₁)))
          (torsionParamQ ‖x ⟨i₁.val, hlt.1⟩ - x ⟨i₂.val, hlt.2.1⟩‖
            ‖x ⟨i₃.val, hlt.2.2⟩ - x ⟨i₂.val, hlt.2.1⟩‖
            ‖x ⟨i₃.val, hlt.2.2⟩ - x ⟨i₁.val, hlt.1⟩‖
            (I.exactDist (v i) (v i₂)) (I.exactDist (v i) (v i₁)))
          (I.distInterval (v i) (v i₃))) = [τStar] := by
      simp only [witnessTorsionSampler, hp]
      split_ifs with hMem
      · rfl
      · exact (hMem hτMemT0).elim
    have hFeas : ∀ j : Fin k, I.graph.Adj (v i) (v ⟨j.val, Nat.lt_trans j.isLt hkLt⟩) →
        ‖x j - torsionCirclePoint (x ⟨i₃.val, hlt.2.2⟩) (x ⟨i₂.val, hlt.2.1⟩)
          (x ⟨i₁.val, hlt.1⟩) (I.exactDist (v i) (v i₂)) (I.exactDist (v i) (v i₁))
          τStar‖ ∈ I.distInterval (v i) (v ⟨j.val, Nat.lt_trans j.isLt hkLt⟩) := by
      intro j hAdjJ
      rw [hx₃, hx₂, hx₁, hxkEq, hxEq j, I.distInterval_symm]
      exact hEdgeReal hAdjJ.symm
    have hSnocEq : ∀ j : Fin (k + 1),
        Fin.snoc (α := fun _ ↦ Vec3) x (torsionCirclePoint (x ⟨i₃.val, hlt.2.2⟩)
          (x ⟨i₂.val, hlt.2.1⟩) (x ⟨i₁.val, hlt.1⟩) (I.exactDist (v i) (v i₂))
          (I.exactDist (v i) (v i₁)) τStar) j = xStar (v ⟨j.val, by omega⟩) := by
      refine Fin.lastCases ?_ (fun j' ↦ ?_)
      · simp only [Fin.snoc_last, Fin.val_last, hx₃, hx₂, hx₁, hxkEq]; rfl
      · rw [Fin.snoc_castSucc]; exact hxEq j'
    rw [hSampEq, List.findSome?_singleton]
    split_ifs with hF
    · exact ibpSearchAux_eq_some_of_realization hReal hRef hGen rem (k + 1) _ (by omega) _ hSnocEq
    · exact absurd hFeas hF

/-- Completeness and non-vacuity of `ibpSearch`: for every realization `xStar` of `I` whose
reference triples along `refTriple` are non-collinear, there exists a valid single-point sampler
under which `ibpSearch` succeeds and recovers `some xStar`. -/
theorem ibpSearch_eq_some_of_realization {I : IDGPInstance V} {n : ℕ} {v : Fin n ≃ V}
    {hn : 3 ≤ n} {refTriple : Fin n → Fin n × Fin n × Fin n}
    {xStar : V → EuclideanSpace ℝ (Fin 3)}
    (hReal : I.IsRealization xStar) (hRef : I.IsValidRefTriple v refTriple)
    (hGen : ∀ i : Fin n, 3 ≤ i.val →
      let (i₁, i₂, i₃) := refTriple i
      ¬ Collinear ℝ ({xStar (v i₃), xStar (v i₂), xStar (v i₁)} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ¬ Collinear ℝ ({xStar (v i₂), xStar (v i₁), xStar (v i)} :
          Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ sampler : Fin n → Set ℝ → List ℝ,
      (∀ (i : Fin n) (T : Set ℝ), ∀ τ ∈ sampler i T, τ ∈ T) ∧
        ibpSearch I v hn (fun a ↦ xStar (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩))
          refTriple sampler = some xStar :=
  ⟨witnessTorsionSampler v refTriple xStar, witnessTorsionSampler_mem v refTriple xStar,
    ibpSearchAux_eq_some_of_realization hReal hRef hGen (n - 3) 3 _ le_rfl
      (fun a ↦ xStar (v ⟨a.val, Nat.lt_of_lt_of_le a.isLt hn⟩)) (fun _ ↦ rfl)⟩

end BranchAndPrune

end Papers.arxiv_2508_09143
