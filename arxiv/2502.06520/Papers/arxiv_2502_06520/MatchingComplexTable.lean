module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Sajal Mukherjee, Pritam
   Chandra Pramanik, "Cancellation of a critical pair in discrete Morse theory and its effect on
   (co)boundary operators", arXiv:2502.06520, https://arxiv.org/abs/2502.06520, DOI:
   https://doi.org/10.1016/j.aam.2026.103094. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06520.MatchingComplexField
public import Papers.arxiv_2502_06520.MainTheorem

/-!
# Morse Boundary Matrix of `V_K7` on `M(K_7)` and Hersh Simultaneous Cancellability

Exact computation of `∂_1^{V_K7} = 0`, the `24 × 4` transpose boundary matrix `(∂_2^{V_K7})^T`
matching Table 1 (`boundary.tex:1292-1354`, `\label{Table1}` / `\label{boundary-table}`) and
`(\partial_2^{\V})^T` (`boundary.tex:1363-1390`), and verification that the two critical pairs
`(η_8, σ_3)` and `(η_{18}, σ_4)` are individually cancellable and satisfy Hersh's simultaneous
cancellability criterion (`\label{t2.9}`, Appendix A `\label{A1}` of `arXiv:2502.06520`), under
standard Lean axioms.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2502_06520

open TauCeti.SetLike (Face)
open AbstractSimplicialComplex Matrix
open scoped Papers.arxiv_2502_06520

/-! ### 1. Bitmask facets, incidence numbers, and DAG depth for `V_K7` -/

/-- Ordered list of `(facetMask, incidence)` pairs of the bitmask `m`, deleting each set bit
of `Fin 21` in ascending lexicographic order with alternating sign `(-1)^idx`. -/
@[expose] def maskFacets (m : ℕ) : List (ℕ × ℤ) :=
  ((List.finRange 21).filter fun k ↦ m.testBit k.1).mapIdx fun r k ↦
    (m ^^^ (1 <<< k.1), (-1 : ℤ) ^ r)

/-- Bitmask incidence number between an upper mask `m₁` and a lower mask `m₂`. -/
@[expose] def maskInc (m₁ m₂ : ℕ) : ℤ :=
  match (maskFacets m₁).find? (fun p ↦ p.1 == m₂) with
  | some p => p.2
  | none => 0

/-- Longest forward `V_K7`-trajectory bound up to `fuel` steps starting from bitmask `m`. -/
@[expose] def maxDepth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m =>
    (maskFacets m).foldl (fun acc p ↦
      match partnerMask p.1 with
      | some b => if b != m then max acc (maxDepth n b + 1) else acc
      | none => acc) 0

/-- Bounded `n`-step bitmask sum over `V_K7`-step-trajectories ending at `target`. -/
@[expose] def maskStepRec (R : Type*) [Semiring R] (w₁ : ℕ → ℕ → ℤ → R)
    (w₂ : ℕ → ℕ → ℤ → ℕ → R) (target : ℕ) : ℕ → ℕ → R
  | 0, _ => 0
  | n + 1, m =>
    (maskFacets m).foldl (fun acc (a, inc1) ↦
      let t1 : R := if a == target then w₁ m a inc1 else 0
      let t2 : R := match partnerMask a with
        | some b => if b != m then w₂ m a inc1 b * maskStepRec R w₁ w₂ target n b else 0
        | none => 0
      acc + t1 + t2) 0

private theorem maskBits_length {q : ℕ} (σ : K7MatchingComplex.RealizationCell q) :
    ((List.finRange 21).filter fun k ↦ (faceMask σ.1.1).testBit k.1).length = q + 1 := by
  let l := (List.finRange 21).filter fun k ↦ (faceMask σ.1.1).testBit k.1
  have hnd : l.Nodup := (List.nodup_finRange 21).filter _
  have hcard : σ.1.1.card =
      (Finset.univ.filter fun k : Fin 21 ↦ (faceMask σ.1.1).testBit k.1).card := by
    conv_lhs => rw [← maskToFinset_faceMask σ.1.1]
    exact card_maskToFinset (faceMask σ.1.1)
  have hto : l.toFinset = Finset.univ.filter fun k : Fin 21 ↦ (faceMask σ.1.1).testBit k.1 := by
    ext k; simp [l]
  exact (List.toFinset_card_of_nodup hnd).symm.trans
    ((congrArg Finset.card hto).trans (hcard.symm.trans σ.2))

private theorem list_ofFn_facets {q : ℕ} (σ : K7MatchingComplex.RealizationCell (q + 1)) :
    List.ofFn (fun j : Fin (q + 2) ↦
      (faceMask (σ.face j).1.1, σ.incidence ℤ (σ.face j))) = maskFacets (faceMask σ.1.1) := by
  let l := (List.finRange 21).filter fun k ↦ (faceMask σ.1.1).testBit k.1
  have hlen : l.length = q + 2 := maskBits_length σ
  let f : Fin (q + 2) → K7Edge := fun j ↦
    fin21EquivK7Edge (l[j.1]'(Nat.lt_of_lt_of_eq j.2 hlen.symm))
  have hf_mem : ∀ j : Fin (q + 2), f j ∈ σ.1.1 := fun j ↦ by
    have hm := List.mem_filter.mp (List.getElem_mem (Nat.lt_of_lt_of_eq j.2 hlen.symm))
    simpa [f, testBit_faceMask] using hm.2
  have hpair_lt : l.Pairwise (· < ·) := ((List.pairwise_lt_finRange 21).filter _).imp id
  have hf_mono : StrictMono f := fun i j hij ↦ by
    rw [fin21EquivK7Edge_lt_iff]
    exact (List.pairwise_iff_getElem.mp hpair_lt) i.1 j.1
      (Nat.lt_of_lt_of_eq i.2 hlen.symm) (Nat.lt_of_lt_of_eq j.2 hlen.symm) hij
  have hv_eq : σ.vertexEmbedding = f := by
    have h1 := Finset.orderEmbOfFin_unique σ.2 σ.vertexEmbedding_mem σ.strictMono_vertexEmbedding
    have h2 := Finset.orderEmbOfFin_unique σ.2 hf_mem hf_mono
    exact h1.trans h2.symm
  unfold maskFacets
  apply List.ext_getElem
  · simp [l, hlen]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_mapIdx]
    let j : Fin (q + 2) := ⟨i, Nat.lt_of_lt_of_eq hi1 (List.length_ofFn)⟩
    let k : Fin 21 := l[i]'(Nat.lt_of_lt_of_eq j.2 hlen.symm)
    have hvk : σ.vertexEmbedding j = fin21EquivK7Edge k := congrFun hv_eq j
    have hk_mem : fin21EquivK7Edge k ∈ σ.1.1 := hvk ▸ σ.vertexEmbedding_mem j
    have hbit : (faceMask σ.1.1).testBit k.1 = true := by
      rw [testBit_faceMask]; exact decide_eq_true hk_mem
    have hfmask : faceMask (σ.face j).1.1 = faceMask σ.1.1 ^^^ (1 <<< k.1) := by
      have he : (σ.face j).1.1 = σ.1.1.erase (fin21EquivK7Edge k) := by
        rw [σ.face_val j, hvk]; congr 1; exact Subsingleton.elim _ _
      rw [he]
      exact Nat.add_right_cancel
        ((faceMask_erase hk_mem).trans (xor_two_pow_add_eq hbit).symm)
    refine Prod.ext hfmask ?_
    simp

private theorem maskInc_eq_incidence {q : ℕ} (σ : K7MatchingComplex.RealizationCell (q + 1))
    (τ : K7MatchingComplex.RealizationCell q) :
    maskInc (faceMask σ.1.1) (faceMask τ.1.1) = σ.incidence ℤ τ := by
  unfold maskInc
  rw [← list_ofFn_facets σ]
  by_cases hsub : τ.1.1 ⊆ σ.1.1
  · obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset τ).mpr hsub
    have hnd : (List.ofFn fun i : Fin (q + 2) ↦ faceMask (σ.face i).1.1).Nodup := by
      rw [List.nodup_ofFn]
      intro a b hab
      exact σ.face_injective (Subtype.ext (Subtype.ext (faceMask_injective hab)))
    have hmem : (faceMask (σ.face j).1.1, σ.incidence ℤ (σ.face j)) ∈
        List.ofFn (fun i : Fin (q + 2) ↦
          (faceMask (σ.face i).1.1, σ.incidence ℤ (σ.face i))) := by
      rw [List.mem_ofFn]; exact ⟨j, rfl⟩
    have hfind : ∀ (l : List (ℕ × ℤ)), (l.map Prod.fst).Nodup →
        ∀ a b, (a, b) ∈ l → l.find? (fun p ↦ p.1 == a) = some (a, b) := by
      intro l hnd' a b hm
      induction l with
      | nil => cases hm
      | cons hd tl ih =>
        rw [List.map_cons, List.nodup_cons] at hnd'
        rcases List.mem_cons.mp hm with rfl | htl
        · simp [List.find?]
        · have hne : (hd.1 == a) = false := by
            rw [beq_eq_false_iff_ne]
            intro heq
            exact hnd'.1 (heq ▸ List.mem_map.mpr ⟨(a, b), htl, rfl⟩)
          simp only [List.find?, hne]
          exact ih hnd'.2 htl
    have hmap_eq : (List.ofFn fun i : Fin (q + 2) ↦
        (faceMask (σ.face i).1.1, σ.incidence ℤ (σ.face i))).map Prod.fst =
        List.ofFn fun i : Fin (q + 2) ↦ faceMask (σ.face i).1.1 := by
      rw [List.map_ofFn]; rfl
    have hmap : ((List.ofFn fun i : Fin (q + 2) ↦
        (faceMask (σ.face i).1.1, σ.incidence ℤ (σ.face i))).map Prod.fst).Nodup :=
      hmap_eq ▸ hnd
    rw [hfind _ hmap _ _ hmem]
  · have hnone : (List.ofFn fun i : Fin (q + 2) ↦
        (faceMask (σ.face i).1.1, σ.incidence ℤ (σ.face i))).find?
        (fun p ↦ p.1 == faceMask τ.1.1) = none := by
      rw [List.find?_eq_none]
      intro p hp
      rw [List.mem_ofFn] at hp
      obtain ⟨j, rfl⟩ := hp
      simp only [beq_iff_eq]
      intro heq
      have hfeq : σ.face j = τ := Subtype.ext (Subtype.ext (faceMask_injective heq))
      exact hsub ((σ.exists_face_eq_iff_subset τ).mp ⟨j, hfeq⟩)
    rw [hnone, σ.incidence_eq_zero_of_not_subset ℤ hsub]

private theorem maxDepth_descent :
    allFaces231.all (fun m ↦
      (maskFacets m).all (fun p ↦
        match partnerMask p.1 with
        | some b => if b != m then decide (maxDepth 5 b < maxDepth 5 m) else true
        | none => true)) = true := by decide +kernel

private theorem maxDepth_lt_six :
    allFaces231.all (fun m ↦ decide (maxDepth 5 m < 6)) = true := by decide +kernel

private theorem maxDepth_step_lt {q : ℕ} (σ β : K7MatchingComplex.RealizationCell (q + 1))
    {α : Face K7MatchingComplex} (hs : α.1 ⊆ σ.1.1) (hu : (α, σ.1) ∉ V_K7)
    (hp : (α, β.1) ∈ V_K7) (hc : σ.1.1.card = α.1.card + 1) :
    maxDepth 5 (faceMask β.1.1) < maxDepth 5 (faceMask σ.1.1) := by
  let α' : K7MatchingComplex.RealizationCell q := ⟨α, Nat.succ.inj (hc.symm.trans σ.2)⟩
  obtain ⟨j, hj⟩ := (σ.exists_face_eq_iff_subset α').mpr hs
  have hmem_f : (faceMask (σ.face j).1.1, σ.incidence ℤ (σ.face j)) ∈
      maskFacets (faceMask σ.1.1) := by
    rw [← list_ofFn_facets σ, List.mem_ofFn]; exact ⟨j, rfl⟩
  have hpm : partnerMask (faceMask (σ.face j).1.1) = some (faceMask β.1.1) := by
    have hαeq : (σ.face j).1 = α := congrArg (·.1) hj
    exact mem_V_K7_iff.mp (show ((σ.face j).1, β.1) ∈ V_K7 from hαeq ▸ hp)
  have hne : (faceMask β.1.1 != faceMask σ.1.1) = true := by
    rw [bne_iff_ne]
    intro heq
    have hbeq : β = σ := Subtype.ext (Subtype.ext (faceMask_injective heq))
    exact hu (hbeq ▸ hp)
  have hchk := List.all_eq_true.mp maxDepth_descent (faceMask σ.1.1) (mem_k7Matching_iff.mp σ.1.2)
  have hchk2 := List.all_eq_true.mp hchk _ hmem_f
  rw [hpm] at hchk2
  dsimp only at hchk2
  rw [hne] at hchk2
  exact decide_eq_true_eq.mp (by simpa using hchk2)

/-! ### 2. Generic weighted 1-step recurrence on `StepTrajectory V_K7` -/

private def trajPathWeight {R : Type*} [CommSemiring R] {k : ℕ}
    (w₂ : K7MatchingComplex.RealizationCell (k + 1) → K7MatchingComplex.RealizationCell k →
      K7MatchingComplex.RealizationCell (k + 1) → R) :
    ∀ {σ β : K7MatchingComplex.RealizationCell (k + 1)},
      K7MatchingComplex.Trajectory V_K7 σ β → R
  | _, _, .nil => 1
  | σ, _, .cons (β₁ := β₁) α _ hc _ _ r =>
    let α' : K7MatchingComplex.RealizationCell k := ⟨α, Nat.succ.inj (hc.symm.trans σ.2)⟩
    w₂ σ α' β₁ * trajPathWeight w₂ r

private def stepPathWeight {R : Type*} [CommSemiring R] {k : ℕ}
    (w₁ : K7MatchingComplex.RealizationCell (k + 1) → K7MatchingComplex.RealizationCell k → R)
    (w₂ : K7MatchingComplex.RealizationCell (k + 1) → K7MatchingComplex.RealizationCell k →
      K7MatchingComplex.RealizationCell (k + 1) → R)
    {σ : K7MatchingComplex.RealizationCell (k + 1)} {τ : K7MatchingComplex.RealizationCell k}
    (P : K7MatchingComplex.StepTrajectory V_K7 σ τ) : R :=
  trajPathWeight w₂ P.init * w₁ P.lastUpper τ

private theorem stepPathWeight_intWeight {k : ℕ}
    {σ : K7MatchingComplex.RealizationCell (k + 1)} {τ : K7MatchingComplex.RealizationCell k}
    (P : K7MatchingComplex.StepTrajectory V_K7 σ τ) :
    stepPathWeight (fun a b ↦ a.incidence ℤ b)
      (fun a α b ↦ -(a.incidence ℤ α * b.incidence ℤ α)) P = P.weight ℤ := by
  have htr : ∀ {a b : K7MatchingComplex.RealizationCell (k + 1)}
      (T : K7MatchingComplex.Trajectory V_K7 a b),
      trajPathWeight (fun x α y ↦ -(x.incidence ℤ α * y.incidence ℤ α)) T = T.weight ℤ := by
    intro a b T
    induction T with
    | nil => rfl
    | cons α _ hc _ _ _ ih =>
      simp [trajPathWeight, ih]
  simp [stepPathWeight, htr P.init, StepTrajectory.weight_def]

private theorem stepPathWeight_one {k : ℕ}
    {σ : K7MatchingComplex.RealizationCell (k + 1)} {τ : K7MatchingComplex.RealizationCell k}
    (P : K7MatchingComplex.StepTrajectory V_K7 σ τ) :
    stepPathWeight (R := ℕ) (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) P = 1 := by
  have htr : ∀ {a b : K7MatchingComplex.RealizationCell (k + 1)}
      (T : K7MatchingComplex.Trajectory V_K7 a b),
      trajPathWeight (R := ℕ) (fun _ _ _ ↦ 1) T = 1 := by
    intro a b T
    induction T with
    | nil => rfl
    | cons _ _ _ _ _ _ ih => simp [trajPathWeight, ih]
  rw [stepPathWeight, htr P.init, mul_one]

private theorem exists_partner_of_partnerMask {k : ℕ} (α : K7MatchingComplex.RealizationCell k)
    {b : ℕ} (hpm : partnerMask (faceMask α.1.1) = some b) :
    ∃ β : K7MatchingComplex.RealizationCell (k + 1), faceMask β.1.1 = b ∧ (α.1, β.1) ∈ V_K7 := by
  have hm : faceMask α.1.1 ∈ allFaces231 := mem_k7Matching_iff.mp α.1.2
  obtain ⟨hs, hbit, hb, hand⟩ := vmask_and_partner_eq_zero hm hpm
  let t : Fin 21 := colexIdx ⟨stageOf (faceMask α.1.1), hs⟩
  have hnot : fin21EquivK7Edge t ∉ α.1.1 := by
    intro hmem
    have htrue : (faceMask α.1.1).testBit t.1 = true := by
      rw [testBit_faceMask]; exact decide_eq_true hmem
    exact Bool.false_ne_true (hbit.symm.trans htrue)
  have hinsK : insert (fin21EquivK7Edge t) α.1.1 ∈ K7MatchingComplex :=
    (insert_mem_k7Matching_iff hnot).mpr hand
  have hcard : (insert (fin21EquivK7Edge t) α.1.1).card = k + 2 := by
    rw [Finset.card_insert_of_notMem hnot, α.2]
  let β : K7MatchingComplex.RealizationCell (k + 1) :=
    ⟨⟨insert (fin21EquivK7Edge t) α.1.1, hinsK⟩, hcard⟩
  have hbm : faceMask β.1.1 = b := by rw [hb]; exact faceMask_insert hnot
  exact ⟨β, hbm, mem_V_K7_iff.mpr (hbm.symm ▸ hpm)⟩

private theorem foldl_sum_facets {R : Type*} [CommSemiring R] (f : ℕ → ℤ → R)
    (l : List (ℕ × ℤ)) (acc : R) :
    l.foldl (fun a p ↦ a + f p.1 p.2) acc = acc + (l.map fun p ↦ f p.1 p.2).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, add_assoc]

private theorem stepTotalWeight_eq_maskStepRec {R : Type*} [CommSemiring R] {k : ℕ}
    (w₁ : K7MatchingComplex.RealizationCell (k + 1) → K7MatchingComplex.RealizationCell k → R)
    (w₂ : K7MatchingComplex.RealizationCell (k + 1) → K7MatchingComplex.RealizationCell k →
      K7MatchingComplex.RealizationCell (k + 1) → R)
    (w₁M : ℕ → ℕ → ℤ → R) (w₂M : ℕ → ℕ → ℤ → ℕ → R)
    (hw₁ : ∀ (σ : K7MatchingComplex.RealizationCell (k + 1)) (j : Fin (k + 2)),
      w₁ σ (σ.face j) =
        w₁M (faceMask σ.1.1) (faceMask (σ.face j).1.1) (σ.incidence ℤ (σ.face j)))
    (hw₂ : ∀ (σ : K7MatchingComplex.RealizationCell (k + 1)) (j : Fin (k + 2))
      (β : K7MatchingComplex.RealizationCell (k + 1)),
      ((σ.face j).1, β.1) ∈ V_K7 →
      w₂ σ (σ.face j) β =
        w₂M (faceMask σ.1.1) (faceMask (σ.face j).1.1) (σ.incidence ℤ (σ.face j))
          (faceMask β.1.1))
    (τ : K7MatchingComplex.FieldCriticalCell V_K7 k) :
    ∀ (n : ℕ) (σ : K7MatchingComplex.RealizationCell (k + 1)),
      maxDepth 5 (faceMask σ.1.1) < n →
      (∑ᶠ P : K7MatchingComplex.StepTrajectory V_K7 σ τ.1, stepPathWeight w₁ w₂ P) =
        maskStepRec R w₁M w₂M (faceMask τ.1.1) n (faceMask σ.1.1) := by
  intro n
  induction n with
  | zero => intro σ hlt; omega
  | succ n ih =>
    intro σ hlt
    classical
    have hfin := isGradientVectorField_V_K7.finite_stepTrajectory σ τ.1
    let _ := Fintype.ofFinite (K7MatchingComplex.StepTrajectory V_K7 σ τ.1)
    let Next (j : Fin (k + 2)) :=
      {β : K7MatchingComplex.RealizationCell (k + 1) // ((σ.face j).1, β.1) ∈ V_K7 ∧ β ≠ σ}
    let _ : ∀ j : Fin (k + 2), Finite (Next j) := fun _ ↦ Subtype.finite
    let _ : ∀ j : Fin (k + 2), Fintype (Next j) := fun j ↦ Fintype.ofFinite (Next j)
    let _ : ∀ (j : Fin (k + 2)) (β : Next j),
        Fintype (K7MatchingComplex.StepTrajectory V_K7 β.1 τ.1) := fun _ β ↦
      @Fintype.ofFinite _ (isGradientVectorField_V_K7.finite_stepTrajectory β.1 τ.1)
    let splitEquiv : K7MatchingComplex.StepTrajectory V_K7 σ τ.1 ≃
        {j : Fin (k + 2) // σ.face j = τ.1} ⊕
        (Σ (j : Fin (k + 2)) (β : Next j),
          K7MatchingComplex.StepTrajectory V_K7 β.1 τ.1) :=
      { toFun := fun P ↦
          match P with
          | ⟨_, .nil, hsL, _⟩ =>
            let h := (σ.exists_face_eq_iff_subset τ.1).mpr hsL
            .inl ⟨h.choose, h.choose_spec⟩
          | ⟨last, .cons (β₁ := β) α hs hc hu hp r, hsL, huL⟩ =>
            let α' : K7MatchingComplex.RealizationCell k :=
              ⟨α, Nat.succ.inj (hc.symm.trans σ.2)⟩
            let h := (σ.exists_face_eq_iff_subset α').mpr hs
            have hface : (σ.face h.choose).1 = α := congrArg (·.1) h.choose_spec
            have hne : β ≠ σ := fun he ↦ hu (he ▸ hp)
            .inr ⟨h.choose, ⟨β, hface.symm ▸ hp, hne⟩, ⟨last, r, hsL, huL⟩⟩
        invFun := fun
          | .inl ⟨j, hj⟩ =>
            StepTrajectory.single σ τ.1 (hj ▸ σ.face_val_subset j) τ.2.not_mem_left
          | .inr ⟨j, ⟨β, hp, hne⟩, r⟩ =>
            have hu : ((σ.face j).1, σ.1) ∉ V_K7 := fun h ↦
              hne (Subtype.ext (isGradientVectorField_V_K7.1.eq_of_mem_left hp h))
            StepTrajectory.consCell (σ.face j) (σ.face_val_subset j) hu hp r
        left_inv := fun P ↦ by
          rcases P with ⟨last, init, hsL, huL⟩
          cases init with
          | nil => exact StepTrajectory.ext_stepPairs rfl
          | cons α hs hc hu hp r =>
            apply StepTrajectory.ext_stepPairs
            dsimp only
            let α' : K7MatchingComplex.RealizationCell k :=
              ⟨α, Nat.succ.inj (hc.symm.trans σ.2)⟩
            let h := (σ.exists_face_eq_iff_subset α').mpr hs
            have hface : (σ.face h.choose).1 = α := congrArg (·.1) h.choose_spec
            change ((σ.face h.choose).1, _) :: r.stepPairs = (α, _) :: r.stepPairs
            rw [hface]
        right_inv := fun x ↦ by
          rcases x with ⟨j, hj⟩ | ⟨j, ⟨β, hp, hne⟩, r⟩
          · dsimp only
            let h := (σ.exists_face_eq_iff_subset τ.1).mpr (hj ▸ σ.face_val_subset j)
            have hjeq : h.choose = j := σ.face_injective (h.choose_spec.trans hj.symm)
            exact congrArg Sum.inl (Subtype.ext hjeq)
          · dsimp only
            let h := (σ.exists_face_eq_iff_subset (σ.face j)).mpr (σ.face_val_subset j)
            have hjeq : h.choose = j := σ.face_injective h.choose_spec
            have hmk : ∀ (j₁ j₂ : Fin (k + 2)) (hj : j₁ = j₂)
                (β : K7MatchingComplex.RealizationCell (k + 1))
                (hp₁ : ((σ.face j₁).1, β.1) ∈ V_K7) (hp₂ : ((σ.face j₂).1, β.1) ∈ V_K7)
                (hne : β ≠ σ) (r : K7MatchingComplex.StepTrajectory V_K7 β τ.1),
                (⟨j₁, ⟨β, hp₁, hne⟩, r⟩ : (j : Fin (k + 2)) × (β : Next j) ×
                  K7MatchingComplex.StepTrajectory V_K7 β.1 τ.1) =
                ⟨j₂, ⟨β, hp₂, hne⟩, r⟩ := by
              intro j₁ j₂ hj; subst hj; intro _ _ _ _ _; rfl
            exact congrArg Sum.inr (hmk _ _ hjeq β (congrArg (·.1) h.choose_spec ▸ hp) hp hne r) }
    rw [finsum_eq_sum_of_fintype]
    have hsplit := Fintype.sum_equiv splitEquiv
      (fun P ↦ stepPathWeight w₁ w₂ P)
      (Sum.elim (fun p : {j : Fin (k + 2) // σ.face j = τ.1} ↦ w₁ σ (σ.face p.1))
        (fun q : Σ (j : Fin (k + 2)) (β : Next j),
            K7MatchingComplex.StepTrajectory V_K7 β.1 τ.1 ↦
          w₂ σ (σ.face q.1) q.2.1.1 * stepPathWeight w₁ w₂ q.2.2))
      (fun P ↦ by
        rcases P with ⟨last, init, hsL, huL⟩
        cases init with
        | nil =>
          dsimp only [splitEquiv, Equiv.coe_fn_mk, Sum.elim_inl, stepPathWeight, trajPathWeight,
            StepTrajectory.lastUpper]
          let h := (σ.exists_face_eq_iff_subset τ.1).mpr hsL
          rw [one_mul, h.choose_spec]
        | cons α hs hc hu hp r =>
          dsimp only [splitEquiv, Equiv.coe_fn_mk, Sum.elim_inr, stepPathWeight, trajPathWeight,
            StepTrajectory.lastUpper]
          let α' : K7MatchingComplex.RealizationCell k :=
            ⟨α, Nat.succ.inj (hc.symm.trans σ.2)⟩
          let h := (σ.exists_face_eq_iff_subset α').mpr hs
          change w₂ σ α' _ * trajPathWeight w₂ r * w₁ last τ.1 =
            w₂ σ (σ.face h.choose) _ * (trajPathWeight w₂ r * w₁ last τ.1)
          rw [h.choose_spec, mul_assoc])
    rw [hsplit, Fintype.sum_sum_type]
    dsimp only [Sum.elim]
    have hsum1 :
        (∑ p : {j : Fin (k + 2) // σ.face j = τ.1}, w₁ σ (σ.face p.1)) =
          ∑ j : Fin (k + 2),
            if faceMask (σ.face j).1.1 == faceMask τ.1.1 then
              w₁M (faceMask σ.1.1) (faceMask (σ.face j).1.1) (σ.incidence ℤ (σ.face j))
            else 0 := by
      have heq_pred : ∀ j : Fin (k + 2),
          (faceMask (σ.face j).1.1 == faceMask τ.1.1) = true ↔ σ.face j = τ.1 := fun j ↦ by
        simp only [beq_iff_eq]
        exact ⟨fun h ↦ Subtype.ext (Subtype.ext (faceMask_injective h)),
          fun h ↦ congrArg (fun c ↦ faceMask c.1.1) h⟩
      rw [← Finset.sum_subtype (Finset.univ.filter fun j : Fin (k + 2) ↦ σ.face j = τ.1)
        (by simp) (fun j ↦ w₁ σ (σ.face j)), Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : σ.face j = τ.1
      · have hbeq : (faceMask (σ.face j).1.1 == faceMask τ.1.1) = true := (heq_pred j).mpr hj
        rw [ite_eq_left hj, ite_eq_left hbeq, hw₁]
      · have hbeq : (faceMask (σ.face j).1.1 == faceMask τ.1.1) = false := by
          cases hb : (faceMask (σ.face j).1.1 == faceMask τ.1.1)
          · rfl
          · exact absurd ((heq_pred j).mp hb) hj
        rw [ite_eq_right hj, ite_eq_right (Bool.eq_false_iff.mp hbeq)]
    have hsum2 :
        (∑ q : Σ (j : Fin (k + 2)) (β : Next j),
            K7MatchingComplex.StepTrajectory V_K7 β.1 τ.1,
          w₂ σ (σ.face q.1) q.2.1.1 * stepPathWeight w₁ w₂ q.2.2) =
          ∑ j : Fin (k + 2),
            match partnerMask (faceMask (σ.face j).1.1) with
            | some b =>
              if b != faceMask σ.1.1 then
                w₂M (faceMask σ.1.1) (faceMask (σ.face j).1.1) (σ.incidence ℤ (σ.face j)) b *
                  maskStepRec R w₁M w₂M (faceMask τ.1.1) n b
              else 0
            | none => 0 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_sigma]
      have hterm : ∀ β : Next j,
          (∑ r : K7MatchingComplex.StepTrajectory V_K7 β.1 τ.1,
            w₂ σ (σ.face j) β.1 * stepPathWeight w₁ w₂ r) =
            w₂ σ (σ.face j) β.1 *
              maskStepRec R w₁M w₂M (faceMask τ.1.1) n (faceMask β.1.1.1) := fun β ↦ by
        rw [← Finset.mul_sum, ← finsum_eq_sum_of_fintype]
        congr 1
        have hu : ((σ.face j).1, σ.1) ∉ V_K7 := fun h ↦
          β.2.2 (Subtype.ext (isGradientVectorField_V_K7.1.eq_of_mem_left β.2.1 h))
        have hlt_b : maxDepth 5 (faceMask β.1.1.1) < n := by
          have hstep := maxDepth_step_lt σ β.1 (σ.face_val_subset j) hu β.2.1
            (σ.2.trans (congrArg (· + 1) (σ.face j).2.symm))
          omega
        exact ih β.1 hlt_b
      simp_rw [hterm]
      cases hpm : partnerMask (faceMask (σ.face j).1.1) with
      | none =>
        have hem : IsEmpty (Next j) := ⟨fun β ↦ by
          have hmem : partnerMask (faceMask (σ.face j).1.1) = some (faceMask β.1.1.1) :=
            mem_V_K7_iff.mp β.2.1
          rw [hpm] at hmem
          cases hmem⟩
        exact @Fintype.sum_empty _ _ _ _ hem _
      | some b =>
        obtain ⟨β₀, hβ₀m, hβ₀V⟩ := exists_partner_of_partnerMask (σ.face j) hpm
        by_cases hne : b = faceMask σ.1.1
        · have hbeq : (b != faceMask σ.1.1) = false := by simp [hne]
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          have hem : IsEmpty (Next j) := ⟨fun β ↦ by
            have h1 : β.1 = β₀ := Subtype.ext (isGradientVectorField_V_K7.1.eq_of_mem_left
              β.2.1 hβ₀V)
            have h2 : β₀ = σ := Subtype.ext (Subtype.ext (faceMask_injective (hβ₀m.trans hne)))
            exact β.2.2 (h1.trans h2)⟩
          exact @Fintype.sum_empty _ _ _ _ hem _
        · have hbeq : (b != faceMask σ.1.1) = true := bne_iff_ne.mpr hne
          have hβ₀_ne : β₀ ≠ σ :=
            fun he ↦ hne (hβ₀m.symm.trans (congrArg (fun c ↦ faceMask c.1.1) he))
          let β₀' : Next j := ⟨β₀, hβ₀V, hβ₀_ne⟩
          have huniq : ∀ β : Next j, β = β₀' := fun β ↦
            Subtype.ext (Subtype.ext (isGradientVectorField_V_K7.1.eq_of_mem_left β.2.1 hβ₀V))
          let _ : Unique (Next j) := ⟨⟨β₀'⟩, huniq⟩
          simp only [hbeq, ↓reduceIte, Fintype.sum_unique]
          change w₂ σ (σ.face j) β₀ *
            maskStepRec R w₁M w₂M (faceMask τ.1.1) n (faceMask β₀.1.1) = _
          rw [hw₂ σ j β₀ hβ₀V, hβ₀m]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    let fStep : ℕ → ℤ → R := fun a inc1 ↦
      (if a == faceMask τ.1.1 then w₁M (faceMask σ.1.1) a inc1 else 0) +
        match partnerMask a with
        | some b => if b != faceMask σ.1.1 then
            w₂M (faceMask σ.1.1) a inc1 b * maskStepRec R w₁M w₂M (faceMask τ.1.1) n b else 0
        | none => 0
    have hfold : (maskFacets (faceMask σ.1.1)).foldl (fun acc (a, inc1) ↦
        let t1 : R := if a == faceMask τ.1.1 then w₁M (faceMask σ.1.1) a inc1 else 0
        let t2 : R := match partnerMask a with
          | some b => if b != faceMask σ.1.1 then
              w₂M (faceMask σ.1.1) a inc1 b * maskStepRec R w₁M w₂M (faceMask τ.1.1) n b else 0
          | none => 0
        acc + t1 + t2) 0 =
        ((maskFacets (faceMask σ.1.1)).map fun p ↦ fStep p.1 p.2).sum := by
      have hf := foldl_sum_facets fStep (maskFacets (faceMask σ.1.1)) 0
      rw [zero_add] at hf
      simpa only [fStep, add_assoc] using hf
    change (∑ j : Fin (k + 2), fStep (faceMask (σ.face j).1.1) (σ.incidence ℤ (σ.face j))) =
      maskStepRec R w₁M w₂M (faceMask τ.1.1) (n + 1) (faceMask σ.1.1)
    rw [maskStepRec, hfold, ← list_ofFn_facets σ, List.map_ofFn, ← Fin.sum_ofFn]
    rfl

/-- Bitmask evaluation formula for `K7MatchingComplex.discreteMorseBoundaryCoeff V_K7 ℤ σ τ`. -/
theorem discreteMorseBoundaryCoeff_V_K7_eq_maskStepRec {k : ℕ}
    (σ : K7MatchingComplex.FieldCriticalCell V_K7 (k + 1))
    (τ : K7MatchingComplex.FieldCriticalCell V_K7 k) :
    K7MatchingComplex.discreteMorseBoundaryCoeff V_K7 ℤ σ τ =
      maskStepRec ℤ (fun _ _ inc1 ↦ inc1) (fun _ a inc1 b ↦ -(inc1 * maskInc b a))
        (faceMask τ.1.1.1) 6 (faceMask σ.1.1.1) := by
  have hlt : maxDepth 5 (faceMask σ.1.1.1) < 6 := by
    have hchk := List.all_eq_true.mp maxDepth_lt_six (faceMask σ.1.1.1)
      (mem_k7Matching_iff.mp σ.1.1.2)
    exact decide_eq_true_eq.mp hchk
  have hrec := stepTotalWeight_eq_maskStepRec (R := ℤ) (k := k)
    (fun a b ↦ a.incidence ℤ b) (fun a α b ↦ -(a.incidence ℤ α * b.incidence ℤ α))
    (fun _ _ inc1 ↦ inc1) (fun _ a inc1 b ↦ -(inc1 * maskInc b a))
    (fun _ _ ↦ rfl) (fun σ' j β _ ↦ by rw [maskInc_eq_incidence β (σ'.face j)])
    τ 6 σ.1 hlt
  rw [K7MatchingComplex.discreteMorseBoundaryCoeff_def]
  simpa [stepPathWeight_intWeight] using hrec

/-- Bitmask cardinality formula for `K7MatchingComplex.StepTrajectory V_K7 σ.1 τ.1`. -/
theorem natCard_stepTrajectory_V_K7_eq_maskStepRec {k : ℕ}
    (σ : K7MatchingComplex.FieldCriticalCell V_K7 (k + 1))
    (τ : K7MatchingComplex.FieldCriticalCell V_K7 k) :
    Nat.card (K7MatchingComplex.StepTrajectory V_K7 σ.1 τ.1) =
      maskStepRec ℕ (fun _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1)
        (faceMask τ.1.1.1) 6 (faceMask σ.1.1.1) := by
  have hlt : maxDepth 5 (faceMask σ.1.1.1) < 6 := by
    have hchk := List.all_eq_true.mp maxDepth_lt_six (faceMask σ.1.1.1)
      (mem_k7Matching_iff.mp σ.1.1.2)
    exact decide_eq_true_eq.mp hchk
  have hrec := stepTotalWeight_eq_maskStepRec (R := ℕ) (k := k)
    (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1)
    (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) τ 6 σ.1 hlt
  have hfin := isGradientVectorField_V_K7.finite_stepTrajectory σ.1 τ.1
  let _ := Fintype.ofFinite (K7MatchingComplex.StepTrajectory V_K7 σ.1 τ.1)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones]
  rw [finsum_eq_sum_of_fintype] at hrec
  simpa [stepPathWeight_one] using hrec

/-! ### 3. Exact `V_K7` boundary operators (`∂_1 = 0` and Table 1 for `∂_2`) -/

/-- Row `i` of Table 1 (`boundary.tex:1292-1354`, `(\partial_2^{\V})^T` at
`boundary.tex:1363-1390`) corresponding to critical `2`-cell `η_{i+1}`. -/
@[expose] def table1Row (i : Fin 24) : Fin 4 → ℤ :=
  match i.1 with
  | 0  => ![ 0,  1, -1,  0] | 1  => ![ 1, -1, -1,  0]
  | 2  => ![ 1,  0, -1,  1] | 3  => ![ 0,  1,  1, -1]
  | 4  => ![ 1,  0,  0, -1] | 5  => ![-1,  1,  0, -1]
  | 6  => ![-1,  0,  0,  1] | 7  => ![ 0, -1,  1,  0]
  | 8  => ![-1,  1,  1,  0] | 9  => ![-1,  0,  1, -1]
  | 10 => ![-1,  1,  1,  0] | 11 => ![ 1, -1,  0,  1]
  | 12 => ![ 0, -1, -1,  1] | 13 => ![ 0, -1, -1,  1]
  | 14 => ![ 0,  1, -1,  0] | 15 => ![ 1,  0,  0, -1]
  | 16 => ![ 1, -1,  0,  1] | 17 => ![-1,  0,  0,  1]
  | 18 => ![-1,  1,  0, -1] | 19 => ![ 1, -1, -1,  0]
  | 20 => ![-1,  0,  1, -1] | 21 => ![ 0, -1,  1,  0]
  | 22 => ![ 0,  1,  1, -1] | _  => ![ 1,  0, -1,  1]

/-- The explicit `24 × 4` integer matrix `(∂_2^{V_K7})^T` from Table 1
(`boundary.tex:1292-1354`, `1363-1390`). -/
@[expose] def table1Matrix : Matrix (Fin 24) (Fin 4) ℤ :=
  Matrix.of table1Row

/-- Entrywise evaluation of `table1Matrix`. -/
@[simp] theorem table1Matrix_apply (i : Fin 24) (j : Fin 4) :
    table1Matrix i j = table1Row i j := rfl

private theorem dp1_zero_check :
    (List.finRange 4).all (fun j ↦
      maskStepRec ℤ (fun _ _ inc1 ↦ inc1) (fun _ a inc1 b ↦ -(inc1 * maskInc b a))
        (crit0Mask 0) 6 (crit1Mask j) == 0) = true := by decide +kernel

private theorem dp2_table1_check :
    (List.finRange 24).all (fun i ↦
      (List.finRange 4).all (fun j ↦
        maskStepRec ℤ (fun _ _ inc1 ↦ inc1) (fun _ a inc1 b ↦ -(inc1 * maskInc b a))
          (crit1Mask j) 6 (crit2Mask i) == table1Row i j)) = true := by decide +kernel

/-- All four `V_K7`-critical `1`-simplices have zero `V_K7`-Morse boundary coefficient onto the
unique critical `0`-simplex `τ_0` (`boundary.tex:1290`). -/
theorem discreteMorseBoundaryCoeff_V_K7_one_zero (j : Fin 4) :
    K7MatchingComplex.discreteMorseBoundaryCoeff V_K7 ℤ (crit1_V_K7 j) (crit0_V_K7 0) = 0 := by
  rw [discreteMorseBoundaryCoeff_V_K7_eq_maskStepRec, faceMask_crit1, faceMask_crit0]
  have h := List.all_eq_true.mp dp1_zero_check j (List.mem_finRange j)
  exact beq_iff_eq.mp h

/-- `∂_1^{V_K7} = 0` on `C_1^{V_K7}(M(K_7); ℤ)` (`boundary.tex:1290`). -/
theorem morseBoundary_V_K7_one_eq_zero :
    K7MatchingComplex.morseBoundary V_K7 ℤ 0 = 0 := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring <| Finsupp.ext fun τ ↦ ?_
  obtain ⟨j, rfl⟩ := crit1_V_K7.surjective σ
  obtain ⟨i, rfl⟩ := crit0_V_K7.surjective τ
  fin_cases i
  simp [discreteMorseBoundaryCoeff_V_K7_one_zero]

/-- Exact agreement of `K7MatchingComplex.discreteMorseBoundaryCoeff V_K7 ℤ (crit2_V_K7 i)
(crit1_V_K7 j)`
with Table 1 (`boundary.tex:1292-1354`). -/
theorem discreteMorseBoundaryCoeff_V_K7_table1 (i : Fin 24) (j : Fin 4) :
    K7MatchingComplex.discreteMorseBoundaryCoeff V_K7 ℤ (crit2_V_K7 i) (crit1_V_K7 j) =
      table1Matrix i j := by
  rw [discreteMorseBoundaryCoeff_V_K7_eq_maskStepRec, faceMask_crit2, faceMask_crit1]
  have h1 := List.all_eq_true.mp dp2_table1_check i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  exact (beq_iff_eq.mp h2).trans (Matrix.of_apply table1Row i j).symm

/-- Basis-sum form of `∂_2^{V_K7}(η_i)` matching Table 1 (`boundary.tex:1292-1354`). -/
theorem morseBoundary_V_K7_two_sum (i : Fin 24) :
    K7MatchingComplex.morseBoundary V_K7 ℤ 1 (Finsupp.single (crit2_V_K7 i) 1) =
      ∑ j : Fin 4, table1Matrix i j • Finsupp.single (crit1_V_K7 j) 1 := by
  ext τ
  obtain ⟨k, rfl⟩ := crit1_V_K7.surjective τ
  rw [K7MatchingComplex.morseBoundary_single_apply, one_mul, discreteMorseBoundaryCoeff_V_K7_table1]
  simp [Finsupp.single_apply, crit1_V_K7.injective.eq_iff]

/-- The transpose matrix `(∂_2^{V_K7})^T` in critical bases equals `table1Matrix`
(`boundary.tex:1363-1390`). -/
theorem morseBoundary_V_K7_two_toMatrix_transpose :
    (basisToMatrix (critBasis ℤ crit2_V_K7) (critBasis ℤ crit1_V_K7)
      (K7MatchingComplex.morseBoundary V_K7 ℤ 1))ᵀ = table1Matrix := by
  ext i j
  simp [discreteMorseBoundaryCoeff_V_K7_table1]

/-! ### 4. Cancellability and Hersh's criterion for `(η_8, σ_3)` and `(η_{18}, σ_4)` -/

private theorem stepCount_check :
    maskStepRec ℕ (fun _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1) (crit1Mask 2) 6 (crit2Mask 7) = 1 ∧
    maskStepRec ℕ (fun _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1) (crit1Mask 3) 6 (crit2Mask 17) = 1 ∧
    maskStepRec ℕ (fun _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1) (crit1Mask 3) 6 (crit2Mask 7) = 0 ∧
    maskStepRec ℕ (fun _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1) (crit1Mask 2) 6 (crit2Mask 17) = 0 := by
  decide +kernel

private theorem isCancellable_of_card_one
    (σ : K7MatchingComplex.FieldCriticalCell V_K7 2)
      (τ : K7MatchingComplex.FieldCriticalCell V_K7 1)
    (hc : Nat.card (K7MatchingComplex.StepTrajectory V_K7 σ.1 τ.1) = 1) :
    K7MatchingComplex.IsCancellablePair V_K7 σ.1 τ.1 := by
  have hfin := isGradientVectorField_V_K7.finite_stepTrajectory σ.1 τ.1
  let _ := Fintype.ofFinite (K7MatchingComplex.StepTrajectory V_K7 σ.1 τ.1)
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff] at hc
  exact ⟨σ.2, τ.2, hc⟩

private theorem isEmpty_of_card_zero
    (σ : K7MatchingComplex.FieldCriticalCell V_K7 2)
      (τ : K7MatchingComplex.FieldCriticalCell V_K7 1)
    (hc : Nat.card (K7MatchingComplex.StepTrajectory V_K7 σ.1 τ.1) = 0) :
    IsEmpty (K7MatchingComplex.StepTrajectory V_K7 σ.1 τ.1) := by
  have hfin := isGradientVectorField_V_K7.finite_stepTrajectory σ.1 τ.1
  let _ := Fintype.ofFinite (K7MatchingComplex.StepTrajectory V_K7 σ.1 τ.1)
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at hc
  exact hc

/-- `(η_8, σ_3)` is a Forman cancellable critical pair in `V_K7` (`boundary.tex:1357`). -/
theorem isCancellablePair_V_K7_eta8_sigma3 :
    K7MatchingComplex.IsCancellablePair V_K7 (crit2_V_K7 7).1 (crit1_V_K7 2).1 := by
  refine isCancellable_of_card_one (crit2_V_K7 7) (crit1_V_K7 2) ?_
  rw [natCard_stepTrajectory_V_K7_eq_maskStepRec, faceMask_crit2, faceMask_crit1]
  exact stepCount_check.1

/-- `(η_{18}, σ_4)` is a Forman cancellable critical pair in `V_K7` (`boundary.tex:1357`). -/
theorem isCancellablePair_V_K7_eta18_sigma4 :
    K7MatchingComplex.IsCancellablePair V_K7 (crit2_V_K7 17).1 (crit1_V_K7 3).1 := by
  refine isCancellable_of_card_one (crit2_V_K7 17) (crit1_V_K7 3) ?_
  rw [natCard_stepTrajectory_V_K7_eq_maskStepRec, faceMask_crit2, faceMask_crit1]
  exact stepCount_check.2.1

/-- There is no `V_K7`-step trajectory from `η_8` to `σ_4`. -/
theorem isEmpty_stepTrajectory_V_K7_eta8_sigma4 :
    IsEmpty (K7MatchingComplex.StepTrajectory V_K7 (crit2_V_K7 7).1 (crit1_V_K7 3).1) := by
  refine isEmpty_of_card_zero (crit2_V_K7 7) (crit1_V_K7 3) ?_
  rw [natCard_stepTrajectory_V_K7_eq_maskStepRec, faceMask_crit2, faceMask_crit1]
  exact stepCount_check.2.2.1

/-- There is no `V_K7`-step trajectory from `η_{18}` to `σ_3`. -/
theorem isEmpty_stepTrajectory_V_K7_eta18_sigma3 :
    IsEmpty (K7MatchingComplex.StepTrajectory V_K7 (crit2_V_K7 17).1 (crit1_V_K7 2).1) := by
  refine isEmpty_of_card_zero (crit2_V_K7 17) (crit1_V_K7 2) ?_
  rw [natCard_stepTrajectory_V_K7_eq_maskStepRec, faceMask_crit2, faceMask_crit1]
  exact stepCount_check.2.2.2

/-- The pair of critical pairs `((η_8, σ_3), (η_{18}, σ_4))` satisfies Hersh's simultaneous
cancellability condition (`\label{t2.9}`, `boundary.tex:1357`). -/
theorem isSimultaneouslyCancellable_V_K7 :
    K7MatchingComplex.IsSimultaneouslyCancellable V_K7 (fun _ : Fin 2 ↦ 1)
      ![(crit2_V_K7 7).1, (crit2_V_K7 17).1] ![(crit1_V_K7 2).1, (crit1_V_K7 3).1] := by
  rw [isSimultaneouslyCancellable_const_iff]
  refine ⟨fun j ↦ ?_, fun ⟨π, hne, hs⟩ ↦ ?_⟩
  · fin_cases j
    · exact isCancellablePair_V_K7_eta8_sigma3
    · exact isCancellablePair_V_K7_eta18_sigma4
  · have hpi0 : π 0 = 1 :=
      (by decide : ∀ p : Equiv.Perm (Fin 2), p ≠ 1 → p 0 = 1) π hne
    have hst : Nonempty (K7MatchingComplex.StepTrajectory V_K7
        (crit2_V_K7 7).1 (crit1_V_K7 3).1) := by
      simpa [hpi0] using hs 0
    exact isEmpty_stepTrajectory_V_K7_eta8_sigma4.false hst.some

end Papers.arxiv_2502_06520
