module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.Kernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FPT Coloring Characterization and Arithmetic Bound (`arXiv:2505.05213`, Section 4)

This module formalizes the combinatorial characterization and arithmetic complexity bound
underlying Theorem 2 (`main.tex:626-667`) of Bentert, Drange, and Haugen,
*"Overlapping Biclustering"* (`arXiv:2505.05213`):

* **`FPTQuotient`**: weighted bipartite critical independent set quotient graph on `Fin q`.
* **`ValidColoring`, `fptInBiq`, `fptMatrixCost`, `HasFPTWitness`**: the `(2k + 1)`-coloring and
  at-most-`2k` split-assignment characterization matching the Word-RAM odometer search in
  `FptProg`.
* **`isYesInstance_iff_hasFPTWitness`**: exact equivalence between yes-instances of BEVS/BEOVS on
  a Rule-1-reduced graph and existence of an FPT witness.
* **`fpt_arith_bound`**: universal constant `C > 0` such that
  `(2k + 1)^(6k) * (2k^2 + 1)^(2k) * (k + 1)^3 ≤ C * k^(11k)` for all `k : ℕ`.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph

section FPTCharacterization

variable {V₁ V₂ : Type*}

/-- Abstract weighted bipartite CIS quotient graph on `q` nodes (`0, …, q - 1`), mirroring the
Word-RAM arrays `cisSide`, `cisWeight`, and `qAdj` in `FptProg`. -/
structure FPTQuotient (q : ℕ) where
  /-- Side of each CIS node: `true` for `V₁`, `false` for `V₂`. -/
  side : Fin q → Bool
  /-- Number of vertices in each CIS node. -/
  weight : Fin q → ℕ
  /-- Every CIS node is nonempty. -/
  weight_pos : ∀ i, 0 < weight i
  /-- Adjacency indicator between CIS nodes. -/
  qAdj : Fin q → Fin q → Bool
  /-- Edges occur only between opposite sides. -/
  qAdj_bip : ∀ i j, qAdj i j = true → side i ≠ side j
  /-- Symmetry of quotient adjacency. -/
  qAdj_symm : ∀ i j, qAdj i j = qAdj j i

/-- The list of CIS indices assigned color `0` (the split color `c` of `main.tex:640`). -/
@[expose] def splitCISList {q k : ℕ} (col : Fin q → Fin (2 * k + 1)) : List (Fin q) :=
  (List.finRange q).filter fun i => (col i).1 == 0

/-- Membership in `splitCISList` is equivalent to having color `0`. -/
theorem mem_splitCISList_iff {q k : ℕ} (col : Fin q → Fin (2 * k + 1)) (i : Fin q) :
    i ∈ splitCISList col ↔ (col i).1 = 0 := by
  simp [splitCISList, List.mem_filter, List.mem_finRange]

/-- `splitCISList` has no duplicate entries. -/
theorem nodup_splitCISList {q k : ℕ} (col : Fin q → Fin (2 * k + 1)) :
    (splitCISList col).Nodup :=
  (List.nodup_finRange q).filter _

/-- `splitCISList` has length at most `q`. -/
theorem length_splitCISList_le_q {q k : ℕ} (col : Fin q → Fin (2 * k + 1)) :
    (splitCISList col).length ≤ q := by
  simpa [splitCISList] using List.length_filter_le _ (List.finRange q)

/-- A `(2k + 1)`-coloring `col : Fin q → Fin (2k + 1)` is *valid* if:
1. in BEOVS (`mode = .oneSided`), no right CIS receives color `0`;
2. the total weight of color-`0` CISs is at most `k` (`main.tex:640-644`). -/
@[expose] def ValidColoring {q : ℕ} (mode : SplitMode) (k : ℕ) (Q : FPTQuotient q)
    (col : Fin q → Fin (2 * k + 1)) : Prop :=
  (mode = .oneSided → ∀ i : Fin q, Q.side i = false → (col i).1 ≠ 0) ∧
  (∑ i : Fin q, if (col i).1 = 0 then Q.weight i else 0) ≤ k

/-- Characterization of `ValidColoring`. -/
theorem validColoring_iff {q : ℕ} (mode : SplitMode) (k : ℕ) (Q : FPTQuotient q)
    (col : Fin q → Fin (2 * k + 1)) :
    ValidColoring mode k Q col ↔
      (mode = .oneSided → ∀ i : Fin q, Q.side i = false → (col i).1 ≠ 0) ∧
      (∑ i : Fin q, if (col i).1 = 0 then Q.weight i else 0) ≤ k := Iff.rfl

/-- In any valid coloring, the number of color-`0` CISs is at most `k`. -/
theorem length_splitCISList_le {q k : ℕ} {mode : SplitMode} {Q : FPTQuotient q}
    {col : Fin q → Fin (2 * k + 1)} (hval : ValidColoring mode k Q col) :
    (splitCISList col).length ≤ k := by
  have h1 : (splitCISList col).length =
      (Finset.univ.filter fun i : Fin q => (col i).1 = 0).card := by
    rw [← List.toFinset_card_of_nodup (nodup_splitCISList col)]
    congr 1
    ext i
    simp [mem_splitCISList_iff]
  rw [h1]
  have h2 : (Finset.univ.filter fun i : Fin q => (col i).1 = 0).card ≤
      ∑ i : Fin q, if (col i).1 = 0 then Q.weight i else 0 := by
    rw [Finset.card_filter]
    exact Finset.sum_le_sum fun i _ => by
      split_ifs with h
      · exact Q.weight_pos i
      · exact le_rfl
  exact h2.trans hval.2

/-- Biclique membership matrix `inBiq i j : Bool` induced by a coloring `col` and a tuple of at
most `2k` `(splitCIS, biclique)` assignments `guess : Fin (2k) → Fin (s * (2k) + 1)` where
`s = (splitCISList col).length`:
* if `col i = j + 1`, then CIS `i` is unsplit in biclique `j`;
* if `col i = 0` with `i = (splitCISList col)[r]`, then `j` belongs to CIS `i` iff some slot
  `t : Fin (2k)` has `guess t = 1 + r * (2k) + j`. -/
@[expose] def fptInBiq {q k : ℕ} (col : Fin q → Fin (2 * k + 1))
    (guess : Fin (2 * k) → Fin ((splitCISList col).length * (2 * k) + 1))
    (i : Fin q) (j : Fin (2 * k)) : Bool :=
  if (col i).1 = j.1 + 1 then true
  else if (col i).1 = 0 then
    (List.finRange (splitCISList col).length).any fun r =>
      ((splitCISList col)[r.1] == i) &&
        (List.finRange (2 * k)).any fun t => (guess t).1 == 1 + r.1 * (2 * k) + j.1
  else false

/-- Total edit cost (splits plus edge edits) of a CIS-level biclique membership matrix `B` on an
`FPTQuotient q`. -/
@[expose] def fptMatrixCost {q k : ℕ} (Q : FPTQuotient q)
    (B : Fin q → Fin (2 * k) → Bool) : ℕ :=
  (∑ i : Fin q, Q.weight i * ((Finset.univ.filter fun j : Fin (2 * k) => B i j = true).card - 1)) +
  (∑ i : Fin q, ∑ p : Fin q,
    if Q.side i = true ∧ Q.side p = false ∧
        ((Q.qAdj i p = true) ≠ ∃ j : Fin (2 * k), B i j = true ∧ B p j = true) then
      Q.weight i * Q.weight p
    else 0)

/-- An FPT witness for `(mode, k, Q)` consists of a valid `(2k+1)`-coloring `col` and a `2k`-tuple
`guess` whose induced biclique membership matrix `B = fptInBiq col guess` assigns every CIS at
least one biclique and achieves `fptMatrixCost Q B ≤ k`. -/
@[expose] def HasFPTWitness {q : ℕ} (mode : SplitMode) (k : ℕ) (Q : FPTQuotient q) : Prop :=
  ∃ (col : Fin q → Fin (2 * k + 1))
    (guess : Fin (2 * k) → Fin ((splitCISList col).length * (2 * k) + 1)),
    ValidColoring mode k Q col ∧
    (∀ i : Fin q, ∃ j : Fin (2 * k), fptInBiq col guess i j = true) ∧
    fptMatrixCost Q (fptInBiq col guess) ≤ k

/-- Helper expressing `fptInBiq` for a color-`0` node `i = (splitCISList col)[r]`. -/
theorem fptInBiq_eq_true_iff_of_zero {q k : ℕ} (col : Fin q → Fin (2 * k + 1))
    (guess : Fin (2 * k) → Fin ((splitCISList col).length * (2 * k) + 1))
    {i : Fin q} (hi0 : (col i).1 = 0) {r : ℕ} (hr : r < (splitCISList col).length)
    (hget : (splitCISList col)[r] = i) (j : Fin (2 * k)) :
    fptInBiq col guess i j = true ↔
      ∃ t : Fin (2 * k), (guess t).1 = 1 + r * (2 * k) + j.1 := by
  simp only [fptInBiq, hi0, Nat.zero_ne_add_one, ↓reduceIte, List.any_eq_true, List.mem_finRange,
    true_and, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨r', hr'eq, t, ht⟩
    have hr_eq : r'.1 = r :=
      ((List.Nodup.getElem_inj_iff (nodup_splitCISList col)).mp (hr'eq.trans hget.symm))
    exact ⟨t, hr_eq ▸ ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨⟨r, hr⟩, hget, t, ht⟩

/-- Helper expressing `fptInBiq` for a nonzero-color node `col i = j₀ + 1`. -/
theorem fptInBiq_eq_true_iff_of_pos {q k : ℕ} (col : Fin q → Fin (2 * k + 1))
    (guess : Fin (2 * k) → Fin ((splitCISList col).length * (2 * k) + 1))
    {i : Fin q} (hpos : 0 < (col i).1) (j : Fin (2 * k)) :
    fptInBiq col guess i j = true ↔ (col i).1 = j.1 + 1 := by
  have hne0 : (col i).1 ≠ 0 := Nat.ne_of_gt hpos
  simp only [fptInBiq, hne0, ↓reduceIte]
  split_ifs with h <;> simp [h]

/-- **Exact FPT Witness Characterization (`main.tex:638-667`)**: on any finite Rule-1-reduced
bipartite graph `G` whose CIS quotient is enumerated by `e : Fin q ≃ CIS G` with matching
`Q : FPTQuotient q`, `(G, k)` is a yes-instance of BEVS/BEOVS iff `HasFPTWitness mode k Q`. -/
theorem isYesInstance_iff_hasFPTWitness [Finite V₁] [Finite V₂]
    {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G)
    (hrr1 : ∀ c : CIS G, survivesRule1 G c) {q : ℕ} (e : Fin q ≃ CIS G) (Q : FPTQuotient q)
    (hside : ∀ i : Fin q, ∀ w ∈ (e i).carrier, w.isLeft = Q.side i)
    (hweight : ∀ i : Fin q, Q.weight i = Nat.card (e i).carrier)
    (hadj : ∀ i p : Fin q, Q.qAdj i p = true ↔ (cisQuotient G).Adj (e i) (e p))
    (k : ℕ) :
    IsYesInstance mode G k ↔ HasFPTWitness mode k Q := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  have hweight' : ∀ i : Fin q, Q.weight i =
      (Finset.univ.filter fun w : V₁ ⊕ V₂ => toCIS G w = e i).card := fun i => by
    rw [hweight i, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
  have hcardL : ∀ i : Fin q, Q.side i = true →
      (Finset.univ.filter fun u : V₁ => e.symm (toCIS G (.inl u)) = i).card = Q.weight i := by
    intro i hi
    rw [hweight' i]
    refine Finset.card_bij (fun u _ => (Sum.inl u : V₁ ⊕ V₂)) ?_ ?_ ?_
    · intro u hu
      have h1 : e.symm (toCIS G (.inl u)) = i := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using congrArg e h1⟩
    · intro u₁ _ u₂ _ h; exact Sum.inl.inj h
    · intro w hw
      have hwc : toCIS G w = e i := (Finset.mem_filter.mp hw).2
      have hws : w.isLeft = true := (hside i w hwc).trans hi
      cases w with
      | inl u =>
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwc, Equiv.symm_apply_apply]⟩,
          rfl⟩
      | inr v => simp at hws
  have hcardR : ∀ p : Fin q, Q.side p = false →
      (Finset.univ.filter fun v : V₂ => e.symm (toCIS G (.inr v)) = p).card = Q.weight p := by
    intro p hp
    rw [hweight' p]
    refine Finset.card_bij (fun v _ => (Sum.inr v : V₁ ⊕ V₂)) ?_ ?_ ?_
    · intro v hv
      have h1 : e.symm (toCIS G (.inr v)) = p := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using congrArg e h1⟩
    · intro v₁ _ v₂ _ h; exact Sum.inr.inj h
    · intro w hw
      have hwc : toCIS G w = e p := (Finset.mem_filter.mp hw).2
      have hws : w.isLeft = false := (hside p w hwc).trans hp
      cases w with
      | inr v =>
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwc, Equiv.symm_apply_apply]⟩,
          rfl⟩
      | inl u => simp at hws
  have hsideL : ∀ u : V₁, Q.side (e.symm (toCIS G (.inl u))) = true := fun u => by
    have h1 := hside (e.symm (toCIS G (.inl u))) (.inl u)
      ((CIS.mem_carrier_iff _ _).mpr (Equiv.apply_symm_apply e _).symm)
    simpa using h1.symm
  have hsideR : ∀ v : V₂, Q.side (e.symm (toCIS G (.inr v))) = false := fun v => by
    have h1 := hside (e.symm (toCIS G (.inr v))) (.inr v)
      ((CIS.mem_carrier_iff _ _).mpr (Equiv.apply_symm_apply e _).symm)
    simpa using h1.symm
  have hcost_bridge : ∀ (B : Fin q → Fin (2 * k) → Bool)
      (hne : ∀ i : Fin q, ∃ j : Fin (2 * k), B i j = true),
      let A : BicliqueAssign V₁ V₂ (Fin (2 * k)) :=
        { leftSets := fun u => Finset.univ.filter fun j => B (e.symm (toCIS G (.inl u))) j = true
          rightSets := fun v => Finset.univ.filter fun j => B (e.symm (toCIS G (.inr v))) j = true
          left_nonempty := fun u => by
            obtain ⟨j, hj⟩ := hne (e.symm (toCIS G (.inl u)))
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
          right_nonempty := fun v => by
            obtain ⟨j, hj⟩ := hne (e.symm (toCIS G (.inr v)))
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩ }
      assignCost G A = fptMatrixCost Q B := by
    intro B hne A
    let rowCard : Fin q → ℕ := fun i =>
      (Finset.univ.filter fun j : Fin (2 * k) => B i j = true).card - 1
    have hsL : splitCostLeft A =
        ∑ i : Fin q, if Q.side i = true then Q.weight i * rowCard i else 0 := by
      rw [splitCostLeft_eq_sum]
      dsimp only [A]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : V₁ => e.symm (toCIS G (.inl u)))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : Q.side i = true
      · rw [ite_eq_left hi]
        have hconst : ∑ u ∈ Finset.univ.filter (fun u : V₁ => e.symm (toCIS G (.inl u)) = i),
            ((Finset.univ.filter fun j : Fin (2 * k) =>
                B (e.symm (toCIS G (.inl u))) j = true).card - 1) =
            ∑ _ ∈ Finset.univ.filter (fun u : V₁ => e.symm (toCIS G (.inl u)) = i),
              rowCard i :=
          Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
        rw [hconst, Finset.sum_const, smul_eq_mul, hcardL i hi]
      · rw [ite_eq_right hi]
        refine Finset.sum_eq_zero fun u hu => ?_
        have h1 : Q.side i = true := (Finset.mem_filter.mp hu).2 ▸ hsideL u
        exact absurd h1 hi
    have hsR : splitCostRight A =
        ∑ i : Fin q, if Q.side i = false then Q.weight i * rowCard i else 0 := by
      rw [splitCostRight_eq_sum]
      dsimp only [A]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : V₂ => e.symm (toCIS G (.inr v)))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : Q.side p = false
      · rw [ite_eq_left hp]
        have hconst : ∑ v ∈ Finset.univ.filter (fun v : V₂ => e.symm (toCIS G (.inr v)) = p),
            ((Finset.univ.filter fun j : Fin (2 * k) =>
                B (e.symm (toCIS G (.inr v))) j = true).card - 1) =
            ∑ _ ∈ Finset.univ.filter (fun v : V₂ => e.symm (toCIS G (.inr v)) = p),
              rowCard p :=
          Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
        rw [hconst, Finset.sum_const, smul_eq_mul, hcardR p hp]
      · rw [ite_eq_right hp]
        refine Finset.sum_eq_zero fun v hv => ?_
        have h1 : Q.side p = false := (Finset.mem_filter.mp hv).2 ▸ hsideR v
        exact absurd h1 hp
    have hs_sum : splitCostLeft A + splitCostRight A = ∑ i : Fin q, Q.weight i * rowCard i := by
      rw [hsL, hsR, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases Q.side i <;> simp
    have he : edgeCost G A = ∑ i : Fin q, ∑ p : Fin q,
        if Q.side i = true ∧ Q.side p = false ∧
            ((Q.qAdj i p = true) ≠ ∃ j : Fin (2 * k), B i j = true ∧ B p j = true) then
          Q.weight i * Q.weight p
        else 0 := by
      rw [edgeCost_eq_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : V₁ => e.symm (toCIS G (.inl u)))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : Q.side i = true
      · have hinner : ∀ u ∈ Finset.univ.filter (fun u : V₁ => e.symm (toCIS G (.inl u)) = i),
            (∑ v : V₂, if needsEdgeEdit G A u v then 1 else 0) =
            ∑ p : Fin q,
              if Q.side i = true ∧ Q.side p = false ∧
                  ((Q.qAdj i p = true) ≠ ∃ j : Fin (2 * k), B i j = true ∧ B p j = true) then
                Q.weight p
              else 0 := by
          intro u hu
          have hui : e.symm (toCIS G (.inl u)) = i := (Finset.mem_filter.mp hu).2
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : V₂ => e.symm (toCIS G (.inr v)))
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : Q.side p = false
          · have hterm : ∀ v ∈ Finset.univ.filter (fun v : V₂ => e.symm (toCIS G (.inr v)) = p),
                (if needsEdgeEdit G A u v then 1 else 0) =
                if ((Q.qAdj i p = true) ≠ ∃ j : Fin (2 * k), B i j = true ∧ B p j = true) then
                  1
                else 0 := by
              intro v hv
              have hvp : e.symm (toCIS G (.inr v)) = p := (Finset.mem_filter.mp hv).2
              have hadj_uv : G.Adj (.inl u) (.inr v) ↔ Q.qAdj i p = true := by
                rw [hadj i p, ← hui, ← hvp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                rfl
              have hinter_uv : (A.leftSets u ∩ A.rightSets v).Nonempty ↔
                  ∃ j : Fin (2 * k), B i j = true ∧ B p j = true := by
                simp only [A, hui, hvp, Finset.Nonempty, Finset.mem_inter, Finset.mem_filter,
                  Finset.mem_univ, true_and]
              have hne_uv : needsEdgeEdit G A u v ↔
                  ((Q.qAdj i p = true) ≠ ∃ j : Fin (2 * k), B i j = true ∧ B p j = true) := by
                simp only [needsEdgeEdit_iff, hadj_uv, hinter_uv, ne_eq, propext_iff]
              by_cases h : needsEdgeEdit G A u v
              · rw [ite_eq_left h, ite_eq_left (hne_uv.mp h)]
              · rw [ite_eq_right h, ite_eq_right (mt hne_uv.mpr h)]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hcardR p hp]
            simp only [hi, hp, true_and]
            split_ifs <;> simp
          · rw [ite_eq_right (fun ⟨_, h, _⟩ => hp h)]
            refine Finset.sum_eq_zero fun v hv => ?_
            have h1 : Q.side p = false := (Finset.mem_filter.mp hv).2 ▸ hsideR v
            exact absurd h1 hp
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hcardL i hi,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp
      · have hempty : Finset.univ.filter (fun u : V₁ => e.symm (toCIS G (.inl u)) = i) = ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hui
          exact hi (hui ▸ hsideL u)
        rw [hempty, Finset.sum_empty]
        symm
        exact Finset.sum_eq_zero fun p _ => by simp [hi]
    rw [assignCost_eq_add, hs_sum, he]
    rfl
  constructor
  · intro hyes
    obtain ⟨A, hcis, hmode, hcost⟩ := exists_cisUniform_assign_fin_two_mul hbip hrr1 hyes
    have hS_ex : ∀ i : Fin q, ∃ S : Finset (Fin (2 * k)), S.Nonempty ∧
        (∀ u : V₁, e.symm (toCIS G (.inl u)) = i → A.leftSets u = S) ∧
        (∀ v : V₂, e.symm (toCIS G (.inr v)) = i → A.rightSets v = S) := by
      intro i
      obtain ⟨w₀, hw₀⟩ := (e i).carrier_nonempty
      cases hw : w₀ with
      | inl u₀ =>
        refine ⟨A.leftSets u₀, A.left_nonempty u₀, ?_, ?_⟩
        · intro u hu
          have hN : G.neighborSet (.inl u) = G.neighborSet (.inl u₀) :=
            (toCIS_eq_iff G _ _).mp
              (((Equiv.symm_apply_eq e).mp hu).trans (hw ▸ hw₀ : toCIS G (.inl u₀) = e i).symm)
          exact hcis.1 u u₀ hN
        · intro v hv
          have h1 : Q.side i = false := hv ▸ hsideR v
          have h2 : Q.side i = true := by
            have := hside i (.inl u₀) (hw ▸ hw₀); simpa using this.symm
          rw [h1] at h2; exact Bool.noConfusion h2
      | inr v₀ =>
        refine ⟨A.rightSets v₀, A.right_nonempty v₀, ?_, ?_⟩
        · intro u hu
          have h1 : Q.side i = true := hu ▸ hsideL u
          have h2 : Q.side i = false := by
            have := hside i (.inr v₀) (hw ▸ hw₀); simpa using this.symm
          rw [h1] at h2; exact Bool.noConfusion h2
        · intro v hv
          have hN : G.neighborSet (.inr v) = G.neighborSet (.inr v₀) :=
            (toCIS_eq_iff G _ _).mp
              (((Equiv.symm_apply_eq e).mp hv).trans (hw ▸ hw₀ : toCIS G (.inr v₀) = e i).symm)
          exact hcis.2 v v₀ hN
    let S : Fin q → Finset (Fin (2 * k)) := fun i => (hS_ex i).choose
    have hS_ne : ∀ i : Fin q, (S i).Nonempty := fun i => (hS_ex i).choose_spec.1
    have hS_L : ∀ u : V₁, A.leftSets u = S (e.symm (toCIS G (.inl u))) :=
      fun u => (hS_ex _).choose_spec.2.1 u rfl
    have hS_R : ∀ v : V₂, A.rightSets v = S (e.symm (toCIS G (.inr v))) :=
      fun v => (hS_ex _).choose_spec.2.2 v rfl
    let B₀ : Fin q → Fin (2 * k) → Bool := fun i j => decide (j ∈ S i)
    have hB₀_ne : ∀ i : Fin q, ∃ j : Fin (2 * k), B₀ i j = true := fun i => by
      obtain ⟨j, hj⟩ := hS_ne i; exact ⟨j, by simp [B₀, hj]⟩
    have hcost_B₀ : fptMatrixCost Q B₀ = assignCost G A := by
      have hb := hcost_bridge B₀ hB₀_ne
      rw [← hb]
      have hA_eq : A =
          { leftSets := fun u =>
              Finset.univ.filter fun j => B₀ (e.symm (toCIS G (.inl u))) j = true
            rightSets := fun v =>
              Finset.univ.filter fun j => B₀ (e.symm (toCIS G (.inr v))) j = true
            left_nonempty := fun u => by
              obtain ⟨j, hj⟩ := hB₀_ne (e.symm (toCIS G (.inl u)))
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
            right_nonempty := fun v => by
              obtain ⟨j, hj⟩ := hB₀_ne (e.symm (toCIS G (.inr v)))
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩ } := by
        cases A with | mk l r _ _ =>
          dsimp only at hS_L hS_R
          congr 1
          · ext u j; simp [B₀, hS_L u]
          · ext v j; simp [B₀, hS_R v]
      conv_rhs => rw [hA_eq]
    let col : Fin q → Fin (2 * k + 1) := fun i =>
      if h1 : (S i).card = 1 then
        ⟨((Finset.card_eq_one.mp h1).choose).1 + 1,
          Nat.succ_lt_succ ((Finset.card_eq_one.mp h1).choose).2⟩
      else ⟨0, Nat.succ_pos _⟩
    have hcol_zero : ∀ i : Fin q, (col i).1 = 0 ↔ 2 ≤ (S i).card := by
      intro i
      dsimp only [col]
      split_ifs with h1
      · exact ⟨False.elim, fun h => by omega⟩
      · have hpos : 1 ≤ (S i).card := Finset.card_pos.mpr (hS_ne i)
        exact ⟨fun _ => by omega, fun _ => rfl⟩
    have hcol_valid : ValidColoring mode k Q col := by
      refine ⟨?_, ?_⟩
      · intro hm i hi h0
        have h2 : 2 ≤ (S i).card := (hcol_zero i).mp h0
        obtain ⟨w₀, hw₀⟩ := (e i).carrier_nonempty
        cases hw : w₀ with
        | inl u =>
          have := hside i (.inl u) (hw ▸ hw₀); rw [hi] at this; simp at this
        | inr v =>
          have hv : e.symm (toCIS G (.inr v)) = i := by
            rw [Equiv.symm_apply_eq]; exact hw ▸ hw₀
          have h1 : (S i).card = 1 := by
            rw [← hv, ← hS_R v]; exact hmode hm v
          omega
      · have hle_split : (∑ i : Fin q, if (col i).1 = 0 then Q.weight i else 0) ≤
            fptMatrixCost Q B₀ := by
          refine le_trans ?_ (Nat.le_add_right _ _)
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with h0
          · have h2 : 2 ≤ (S i).card := (hcol_zero i).mp h0
            have hfc : (Finset.univ.filter fun j : Fin (2 * k) => B₀ i j = true).card =
                (S i).card := by
              congr 1; ext j; simp [B₀]
            rw [hfc]
            exact Nat.le_mul_of_pos_right _ (by omega)
          · exact Nat.zero_le _
        exact hle_split.trans (hcost_B₀.le.trans hcost)
    let L := splitCISList col
    let s := L.length
    let pairs : Finset (Fin s × Fin (2 * k)) :=
      Finset.univ.filter fun p => p.2 ∈ S L[p.1.1]
    have hpairs_card : pairs.card ≤ 2 * k := by
      have hcard_sum : pairs.card = ∑ r : Fin s, (S L[r.1]).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.card_filter]
        congr 1; ext j; simp
      rw [hcard_sum]
      have hterm : ∀ r : Fin s, (S L[r.1]).card ≤
          2 * (Q.weight L[r.1] *
            ((Finset.univ.filter fun j : Fin (2 * k) => B₀ L[r.1] j = true).card - 1)) := by
        intro r
        have hmem : L[r.1] ∈ L := List.getElem_mem r.2
        have h0 : (col L[r.1]).1 = 0 := (mem_splitCISList_iff col _).mp hmem
        have h2 : 2 ≤ (S L[r.1]).card := (hcol_zero _).mp h0
        have hfc : (Finset.univ.filter fun j : Fin (2 * k) => B₀ L[r.1] j = true).card =
            (S L[r.1]).card := by
          congr 1; ext j; simp [B₀]
        rw [hfc]
        have hw1 : 1 ≤ Q.weight L[r.1] := Q.weight_pos _
        have hmul : (S L[r.1]).card - 1 ≤ Q.weight L[r.1] * ((S L[r.1]).card - 1) :=
          Nat.le_mul_of_pos_left _ hw1
        omega
      have hsum_le : (∑ r : Fin s, (S L[r.1]).card) ≤
          ∑ r : Fin s, 2 * (Q.weight L[r.1] *
            ((Finset.univ.filter fun j : Fin (2 * k) => B₀ L[r.1] j = true).card - 1)) :=
        Finset.sum_le_sum fun r _ => hterm r
      have hinj_get : Function.Injective (fun r : Fin s => L[r.1]) := by
        intro r₁ r₂ heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_splitCISList col)).mp heq)
      have hsub_sum : (∑ r : Fin s, Q.weight L[r.1] *
            ((Finset.univ.filter fun j : Fin (2 * k) => B₀ L[r.1] j = true).card - 1)) ≤
          fptMatrixCost Q B₀ := by
        let g : Fin q → ℕ := fun i =>
          Q.weight i * ((Finset.univ.filter fun j : Fin (2 * k) => B₀ i j = true).card - 1)
        change (∑ r : Fin s, g L[r.1]) ≤ fptMatrixCost Q B₀
        rw [← Finset.sum_image (f := g) (g := fun r : Fin s => L[r.1])
          (fun _ _ _ _ h => hinj_get h)]
        exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans
          (Nat.le_add_right _ _)
      rw [← Finset.mul_sum] at hsum_le
      exact hsum_le.trans (Nat.mul_le_mul_left 2 (hsub_sum.trans (hcost_B₀.le.trans hcost)))
    let plist := pairs.toList
    have hplist_len : plist.length ≤ 2 * k := by
      simpa [plist] using hpairs_card
    let guess : Fin (2 * k) → Fin (s * (2 * k) + 1) := fun t =>
      if ht : t.1 < plist.length then
        let p := plist[t.1]
        ⟨1 + p.1.1 * (2 * k) + p.2.1, by
          have h1 : p.1.1 + 1 ≤ s := p.1.2
          have h2 : p.2.1 < 2 * k := p.2.2
          have hmul : (p.1.1 + 1) * (2 * k) ≤ s * (2 * k) := Nat.mul_le_mul_right _ h1
          have hadd : p.1.1 * (2 * k) + 2 * k = (p.1.1 + 1) * (2 * k) := by ring
          omega⟩
      else ⟨0, Nat.succ_pos _⟩
    have hB_eq : fptInBiq col guess = B₀ := by
      funext i j
      apply Bool.eq_iff_iff.mpr
      by_cases h0 : (col i).1 = 0
      · have hmem : i ∈ L := (mem_splitCISList_iff col i).mpr h0
        obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmem
        rw [fptInBiq_eq_true_iff_of_zero col guess h0 hr hget j]
        simp only [B₀, decide_eq_true_eq]
        constructor
        · rintro ⟨t, ht⟩
          dsimp only [guess] at ht
          split_ifs at ht with hlt
          · let p := plist[t.1]
            have hpmem : p ∈ pairs := Finset.mem_toList.mp (List.getElem_mem hlt)
            have hpS : p.2 ∈ S L[p.1.1] := (Finset.mem_filter.mp hpmem).2
            change 1 + p.1.1 * (2 * k) + p.2.1 = 1 + r * (2 * k) + j.1 at ht
            have heq : p.1.1 * (2 * k) + p.2.1 = r * (2 * k) + j.1 := by omega
            have h2k_pos : 0 < 2 * k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
            have hmod : p.2.1 = j.1 := by
              have h1 := congrArg (· % (2 * k)) heq
              rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt p.2.2, Nat.mod_eq_of_lt j.2] at h1
              exact h1
            have hdiv : p.1.1 = r := by
              have h1 : p.1.1 * (2 * k) = r * (2 * k) := by omega
              exact Nat.eq_of_mul_eq_mul_right h2k_pos h1
            have hp2 : p.2 = j := Fin.ext hmod
            have hL_eq : L[p.1.1] = i := by simp only [hdiv, hget]
            rw [← hp2, ← hL_eq]
            exact hpS
          · change 0 = 1 + r * (2 * k) + j.1 at ht; omega
        · intro hjS
          have hpmem : (⟨r, hr⟩, j) ∈ plist :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hget]⟩)
          obtain ⟨idx, hidx, hget_p⟩ := List.getElem_of_mem hpmem
          refine ⟨⟨idx, hidx.trans_le hplist_len⟩, ?_⟩
          simp only [guess, dite_eq_left hidx, hget_p]
      · have hpos : 0 < (col i).1 := Nat.pos_of_ne_zero h0
        rw [fptInBiq_eq_true_iff_of_pos col guess hpos j]
        have h1 : (S i).card = 1 := by
          have hlt := mt (hcol_zero i).mpr h0
          have hge := Finset.card_pos.mpr (hS_ne i)
          omega
        simp only [col, dite_eq_left h1, B₀, decide_eq_true_eq]
        let j₀ := (Finset.card_eq_one.mp h1).choose
        have hsing : S i = {j₀} := (Finset.card_eq_one.mp h1).choose_spec
        change j₀.1 + 1 = j.1 + 1 ↔ j ∈ S i
        rw [hsing, Finset.mem_singleton]
        constructor
        · intro heq; exact Fin.ext (by omega)
        · intro heq; rw [heq]
    refine ⟨col, guess, hcol_valid, ?_, ?_⟩
    · intro i; rw [hB_eq]; exact hB₀_ne i
    · rw [hB_eq, hcost_B₀]; exact hcost
  · rintro ⟨col, guess, hcol_valid, hne, hcost⟩
    let B := fptInBiq col guess
    let A : BicliqueAssign V₁ V₂ (Fin (2 * k)) :=
      { leftSets := fun u => Finset.univ.filter fun j => B (e.symm (toCIS G (.inl u))) j = true
        rightSets := fun v => Finset.univ.filter fun j => B (e.symm (toCIS G (.inr v))) j = true
        left_nonempty := fun u => by
          obtain ⟨j, hj⟩ := hne (e.symm (toCIS G (.inl u)))
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        right_nonempty := fun v => by
          obtain ⟨j, hj⟩ := hne (e.symm (toCIS G (.inr v)))
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩ }
    have hmode : A.RespectsMode mode := by
      intro hm v
      let p := e.symm (toCIS G (.inr v))
      have hne0 : (col p).1 ≠ 0 := hcol_valid.1 hm p (hsideR v)
      have hpos : 0 < (col p).1 := Nat.pos_of_ne_zero hne0
      let j₀ : Fin (2 * k) := ⟨(col p).1 - 1, by have := (col p).2; omega⟩
      have hfilt : (Finset.univ.filter fun j : Fin (2 * k) => B p j = true) = {j₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, B,
          fptInBiq_eq_true_iff_of_pos col guess hpos]
        constructor
        · intro hj; exact Fin.ext (by dsimp [j₀]; omega)
        · intro hj; rw [hj]; dsimp [j₀]; omega
      change (Finset.univ.filter fun j : Fin (2 * k) => B p j = true).card = 1
      rw [hfilt, Finset.card_singleton]
    have hA_cost : assignCost G A ≤ k := (hcost_bridge B hne).le.trans hcost
    exact (isYesInstance_iff_exists_assign hbip k).mpr
      ⟨Fin (2 * k), inferInstance, inferInstance, A, hmode, hA_cost⟩

/-- **Arithmetic upper bound for Theorem 2 (`main.tex:626-667`)**: the search-space product
`(2k + 1)^(6k) * (2k^2 + 1)^(2k) * (k + 1)^3` is bounded by `C * k^(11k)` for a universal positive
constant `C` and all `k : ℕ`. -/
theorem fpt_arith_bound :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      (2 * k + 1) ^ (6 * k) * (2 * k ^ 2 + 1) ^ (2 * k) * (k + 1) ^ 3 ≤ C * k ^ (11 * k) := by
  let K : ℕ := 64 * 3 ^ 8
  let C : ℕ := (2 * K + 1) ^ (6 * K) * (2 * K ^ 2 + 1) ^ (2 * K) * (K + 1) ^ 3
  refine ⟨C, by positivity, fun k => ?_⟩
  by_cases hk : k ≤ K
  · have h1 : (2 * k + 1) ^ (6 * k) ≤ (2 * K + 1) ^ (6 * K) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : (2 * k ^ 2 + 1) ^ (2 * k) ≤ (2 * K ^ 2 + 1) ^ (2 * K) :=
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_left hk 2)) 1) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : (k + 1) ^ 3 ≤ (K + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hpow : 1 ≤ k ^ (11 * k) := by
      cases k with
      | zero => simp
      | succ m => exact Nat.one_le_pow _ _ (Nat.succ_pos m)
    have hprod : (2 * k + 1) ^ (6 * k) * (2 * k ^ 2 + 1) ^ (2 * k) * (k + 1) ^ 3 ≤ C :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    calc (2 * k + 1) ^ (6 * k) * (2 * k ^ 2 + 1) ^ (2 * k) * (k + 1) ^ 3
        ≤ C * 1 := by simpa using hprod
      _ ≤ C * k ^ (11 * k) := Nat.mul_le_mul_left C hpow
  · have hkK : K ≤ k := by omega
    have hk1 : 1 ≤ k := by dsimp [K] at hkK; omega
    have h1 : (2 * k + 1) ^ (6 * k) ≤ 3 ^ (6 * k) * k ^ (6 * k) := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have h2 : (2 * k ^ 2 + 1) ^ (2 * k) ≤ 3 ^ (2 * k) * k ^ (4 * k) := by
      have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk1
      have hbase : 2 * k ^ 2 + 1 ≤ 3 * k ^ 2 := by omega
      calc (2 * k ^ 2 + 1) ^ (2 * k)
          ≤ (3 * k ^ 2) ^ (2 * k) := Nat.pow_le_pow_left hbase _
        _ = 3 ^ (2 * k) * (k ^ 2) ^ (2 * k) := mul_pow _ _ _
        _ = 3 ^ (2 * k) * k ^ (4 * k) := by rw [← pow_mul, show 2 * (2 * k) = 4 * k by ring]
    have h3 : (k + 1) ^ 3 ≤ 64 ^ k := by
      have hk2p : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
      have h8 : 8 ≤ 8 ^ k := by
        calc 8 = 8 ^ 1 := (pow_one 8).symm
          _ ≤ 8 ^ k := Nat.pow_le_pow_right (by omega) hk1
      calc (k + 1) ^ 3
          ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 8 * k ^ 3 := by ring
        _ ≤ 8 ^ k * (2 ^ k) ^ 3 := Nat.mul_le_mul h8 (Nat.pow_le_pow_left hk2p 3)
        _ = 8 ^ k * (2 ^ 3) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm k 3]
        _ = (8 * 2 ^ 3) ^ k := (mul_pow 8 (2 ^ 3) k).symm
        _ = 64 ^ k := by norm_num
    have hK_pow : 3 ^ (6 * k) * 3 ^ (2 * k) * 64 ^ k = K ^ k := by
      calc 3 ^ (6 * k) * 3 ^ (2 * k) * 64 ^ k
          = 3 ^ (8 * k) * 64 ^ k := by rw [← pow_add, show 6 * k + 2 * k = 8 * k by ring]
        _ = (3 ^ 8) ^ k * 64 ^ k := by rw [pow_mul]
        _ = (64 * 3 ^ 8) ^ k := by rw [mul_comm, ← mul_pow]
        _ = K ^ k := rfl
    have hC1 : 1 ≤ C := Nat.succ_le_of_lt (by positivity)
    calc (2 * k + 1) ^ (6 * k) * (2 * k ^ 2 + 1) ^ (2 * k) * (k + 1) ^ 3
        ≤ (3 ^ (6 * k) * k ^ (6 * k)) * (3 ^ (2 * k) * k ^ (4 * k)) * 64 ^ k :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = (3 ^ (6 * k) * 3 ^ (2 * k) * 64 ^ k) * (k ^ (6 * k) * k ^ (4 * k)) := by ring
      _ = K ^ k * k ^ (10 * k) := by
          rw [hK_pow, ← pow_add, show 6 * k + 4 * k = 10 * k by ring]
      _ ≤ k ^ k * k ^ (10 * k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hkK k)
      _ = k ^ (11 * k) := by rw [← pow_add, show k + 10 * k = 11 * k by ring]
      _ = 1 * k ^ (11 * k) := (one_mul _).symm
      _ ≤ C * k ^ (11 * k) := Nat.mul_le_mul_right _ hC1

end FPTCharacterization

end Papers.arxiv_2505_05213
