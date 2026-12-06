module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang He, Jintao Luo, Shuguo Zhang,
   "Ramsey regularity implies no MAD families without uniformization", arXiv:2510.17399v1,
   https://arxiv.org/abs/2510.17399. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17399.FinAlphaEval
public import Papers.arxiv_2510_17399.IndependentFamily
public import Papers.arxiv_2510_17399.MathiasConjecture
public import Papers.arxiv_2510_17399.VitaliAndEdMad

/-!
# Nonexistence of Dedekind-Infinite `Fin^α`-MAD Families and Combined Theorem 3

This module completes the formalization of Section 3 of `arXiv:2510.17399v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Disjointification along a `FubiniTree`** (`disjointifyIdealSeq`,
   `evalSet_inter_seq_mem_ideal`): replacing a sequence `seq : ℕ → ↥𝒜` in an ideal-MAD family
   by pairwise disjoint positive sets `A' m` while preserving `evalSet`-positivity.
2. **Tree-indexed Claims 1 and 2** (`claim_one_fubiniTree`, `claim_two_fubiniTree`): inductive
   cube refinements on `FubiniTree.node rootChildren` for positive subsets of `evalSet` and for
   branch splitting across a family member `x ∈ 𝒜`.
3. **Theorem 3(4) and analytic corollary** (`no_dedekindInfinite_fubiniTreeMad_of_ramsey`,
   `no_dedekindInfinite_finAlphaMad_of_ramsey`, `no_analytic_finAlphaMadFamily`): for every
   countable ordinal `α < ω₁`, there is no Dedekind-infinite `finAlphaIdeal α`-MAD family in a
   good Ramsey pointclass `Γ` (and none is analytic).
4. **Combined Theorem 3** (`further_results`): all four items of Theorem 3 (`mybibtex.tex:163-173`)
   assembled under a single statement.

## Source correspondence

- `mybibtex.tex`:
  - Section 3, Theorem 3(1)–(4), lines 163–173: `no_dedekindInfinite_finAlphaMad_of_ramsey`,
    `no_analytic_finAlphaMadFamily`, `further_results`.
-/

public section

namespace Papers.arxiv_2510_17399

/-! ### 1. Disjointification and sequence helpers -/

private def disjointifyIdealSeq {S : Type*} (seq : ℕ → S → Bool) (m : ℕ) : Set S :=
  boolToSet (seq m) \ ⋃ i ∈ Finset.range m, boolToSet (seq i)

private lemma disjointifyIdealSeq_subset {S : Type*} (seq : ℕ → S → Bool) (m : ℕ) :
    disjointifyIdealSeq seq m ⊆ boolToSet (seq m) :=
  Set.sdiff_subset

private lemma disjointifyIdealSeq_disjoint {S : Type*} (seq : ℕ → S → Bool) :
    Pairwise fun m₁ m₂ ↦ Disjoint (disjointifyIdealSeq seq m₁) (disjointifyIdealSeq seq m₂) := by
  intro m₁ m₂ hne
  refine Set.disjoint_left.mpr fun s hs₁ hs₂ ↦ hne.lt_or_gt.elim
    (fun h ↦ hs₂.2 (Set.mem_biUnion (Finset.mem_range.mpr h) hs₁.1))
    (fun h ↦ hs₁.2 (Set.mem_biUnion (Finset.mem_range.mpr h) hs₂.1))

private lemma disjointifyIdealSeq_notMem {S : Type*} {ℐ : SetIdeal S} {𝒜 : Set (S → Bool)}
    (hMad : IsIdealMadFamily ℐ 𝒜) {seq : ℕ → S → Bool} (hmem : ∀ m, seq m ∈ 𝒜)
    (hinj : Function.Injective seq) (m : ℕ) : disjointifyIdealSeq seq m ∉ ℐ := by
  intro hm
  refine hMad.isIdealAlmostDisjoint.notMem_ideal (hmem m) (ℐ.subset_mem (fun s hs ↦ ?_)
    (ℐ.union_mem hm (ℐ.biUnion_finset_mem (Finset.range m) _ fun i hi ↦
      hMad.isIdealAlmostDisjoint.inter_mem_ideal (hmem m) (hmem i)
        (fun hEq ↦ (Finset.mem_range.mp hi).ne (hinj hEq).symm))))
  by_cases h : ∃ i ∈ Finset.range m, s ∈ boolToSet (seq i)
  · obtain ⟨i, hi, hsi⟩ := h
    exact Or.inr (Set.mem_biUnion hi ⟨hs, hsi⟩)
  · exact Or.inl ⟨hs, fun hu ↦ let ⟨i, hi, hsi⟩ := Set.mem_iUnion₂.mp hu; h ⟨i, hi, hsi⟩⟩

private lemma evalSet_inter_seq_mem_ideal {rootChildren : ℕ → FubiniTree}
    {𝒜 : Set (FubiniTree.Leaf (.node rootChildren) → Bool)}
    (hMad : IsIdealMadFamily (FubiniTree.ideal (.node rootChildren)) 𝒜)
    {seq : ℕ → FubiniTree.Leaf (.node rootChildren) → Bool}
    (hmem : ∀ m, seq m ∈ 𝒜) (hinj : Function.Injective seq) (w : Descriptive.InfSubNat)
    {x : FubiniTree.Leaf (.node rootChildren) → Bool} (hx𝒜 : x ∈ 𝒜)
    (hwx : evalSet rootChildren (disjointifyIdealSeq seq) w.enum ⊆ boolToSet x) (m₀ : ℕ) :
    boolToSet x ∩ disjointifyIdealSeq seq m₀ ∈ FubiniTree.ideal (.node rootChildren) := by
  let ℐ := FubiniTree.ideal (.node rootChildren)
  let A' := disjointifyIdealSeq seq
  have hA' : ∀ m, A' m ∉ ℐ := disjointifyIdealSeq_notMem hMad hmem hinj
  have hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (A' m₁) (A' m₂) := disjointifyIdealSeq_disjoint seq
  refine ℐ.subset_mem (Set.inter_subset_inter_right _ (disjointifyIdealSeq_subset seq m₀))
    (hMad.isIdealAlmostDisjoint.inter_mem_ideal hx𝒜 (hmem m₀) ?_)
  rintro rfl
  let E := evalSet rootChildren A' w.enum
  have hE_sub : E ⊆ ⋃ m : ℕ, A' m := by
    intro z hz
    obtain ⟨s, hs⟩ := mem_evalSet_iff.mp hz
    cases s with
    | nil => exact absurd rfl (evalRoot_ne_nil_of_eq_some hs)
    | cons a₀ rest =>
      exact Set.mem_iUnion.mpr ⟨_, (evalRoot_mem_slice hA' w.enum hs).1⟩
  have hinter : E ∩ boolToSet (seq m₀) ∈ ℐ := by
    refine ℐ.subset_mem (B := (E ∩ A' m₀) ∪
        ⋃ i ∈ Finset.range m₀, boolToSet (seq m₀) ∩ boolToSet (seq i)) ?_
      (ℐ.union_mem (evalSet_inter_mem_ideal hA' hdisj w.strictMono_enum m₀)
        (ℐ.biUnion_finset_mem (Finset.range m₀) _ fun i hi ↦
          hMad.isIdealAlmostDisjoint.inter_mem_ideal (hmem m₀) (hmem i)
            (fun hEq ↦ (Finset.mem_range.mp hi).ne (hinj hEq).symm)))
    rintro s ⟨hsE, hsm₀⟩
    obtain ⟨m, hsm⟩ := Set.mem_iUnion.mp (hE_sub hsE)
    rcases lt_trichotomy m m₀ with hlt | rfl | hgt
    · exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hlt) ⟨hsm₀, hsm.1⟩)
    · exact Or.inl ⟨hsE, hsm⟩
    · exact False.elim (hsm.2 (Set.mem_biUnion (Finset.mem_range.mpr hgt) hsm₀))
  rw [Set.inter_eq_left.mpr hwx] at hinter
  exact evalSet_notMem_ideal (fun i ↦ w.le_enum i) hinter

/-! ### 2. Index-pair sequence helpers for `Nat.rec` constructions -/

private lemma splitLast_aux : ∀ s : List ℕ, s ≠ [] → ∃ prev b, prev ++ [b] = s
  | [], h => absurd rfl h
  | [b], _ => ⟨[], b, rfl⟩
  | a :: c :: cs, _ =>
    let ⟨prev, b, h⟩ := splitLast_aux (c :: cs) (List.cons_ne_nil _ _)
    ⟨a :: prev, b, congrArg (a :: ·) h⟩

private lemma binCode_binDecode_eq (k : ℕ) : binCode (binDecode k) = k := by
  simpa using binListEquiv.right_inv k

private lemma binDecode_binCode_eq (s : List ℕ) : binDecode (binCode s) = s := by
  simpa using binListEquiv.left_inv s

private lemma binDecode_ne_nil_iff {k : ℕ} : binDecode k ≠ [] ↔ 0 < k := by
  constructor
  · intro hne
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hne
    · exact hk
  · intro hk hnil
    have hEq := congrArg binCode hnil
    rw [binCode_binDecode_eq, binCode_nil] at hEq
    omega

private def seqToIdx (arr : ℕ → ℕ × ℕ × List ℕ) (i : ℕ) : ℕ :=
  if i % 2 = 0 then (arr (i / 2)).1 else (arr (i / 2)).2.1

private lemma seqToIdx_two_mul (arr : ℕ → ℕ × ℕ × List ℕ) (k : ℕ) :
    seqToIdx arr (2 * k) = (arr k).1 := by
  simp [seqToIdx, Nat.mul_div_right k (by decide : 0 < 2)]

private lemma seqToIdx_two_mul_add_one (arr : ℕ → ℕ × ℕ × List ℕ) (k : ℕ) :
    seqToIdx arr (2 * k + 1) = (arr k).2.1 := by
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [seqToIdx, hd]

private lemma seqToIdx_update_lt (arr : ℕ → ℕ × ℕ × List ℕ) (k : ℕ) (val : ℕ × ℕ × List ℕ)
    {i : ℕ} (hi : i < 2 * k) :
    seqToIdx (Function.update arr k val) i = seqToIdx arr i := by
  have hne : i / 2 ≠ k := by omega
  simp [seqToIdx, Function.update_of_ne hne]

private lemma walkState_update_lt {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))} (w : Descriptive.InfSubNat)
    (arr : ℕ → ℕ × ℕ × List ℕ) (k : ℕ) (val : ℕ × ℕ × List ℕ) {s : List ℕ}
    (hs : binCode s < k) :
    walkState rootChildren A' (w.enum ∘ seqToIdx (Function.update arr k val)) s =
      walkState rootChildren A' (w.enum ∘ seqToIdx arr) s :=
  walkState_congr_lt rootChildren A' s fun i hi ↦
    congrArg w.enum (seqToIdx_update_lt arr k val (by omega))

private lemma strictMono_seqToIdx (arr : ℕ → ℕ × ℕ × List ℕ)
    (h1 : ∀ k : ℕ, (arr k).1 < (arr k).2.1)
    (h2 : ∀ k : ℕ, (arr k).2.1 < (arr (k + 1)).1) :
    StrictMono (seqToIdx arr) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  by_cases hm : i % 2 = 0
  · have hi0 : i = 2 * (i / 2) := by omega
    rw [hi0, seqToIdx_two_mul, seqToIdx_two_mul_add_one]
    exact h1 (i / 2)
  · have hi1 : i = 2 * (i / 2) + 1 := by omega
    rw [hi1, show 2 * (i / 2) + 1 + 1 = 2 * (i / 2 + 1) by omega,
      seqToIdx_two_mul_add_one, seqToIdx_two_mul]
    exact h2 (i / 2)

private lemma natRec_prefix_eq {α : Type*} {Inv : ℕ → (ℕ → α) → Prop}
    (seq : (k : ℕ) → { arr : ℕ → α // Inv k arr })
    (hstep : ∀ k i, i < k → (seq (k + 1)).1 i = (seq k).1 i) :
    ∀ n m i, i < m → m ≤ n → (seq n).1 i = (seq m).1 i
  | 0, m, i, him, hmn => by omega
  | n + 1, m, i, him, hmn => by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · exact (hstep n i (Nat.lt_of_lt_of_le him (Nat.le_of_lt_succ hlt))).trans
        (natRec_prefix_eq seq hstep n m i him (Nat.le_of_lt_succ hlt))

/-! ### 3. Claim 1 and Claim 2 for `FubiniTree` -/

/-- **Tree-indexed Claim 1**: every `ideal`-positive subset `C ⊆ evalSet rootChildren A' w.enum`
contains `evalSet rootChildren A' y.enum` for some `y ∈ [w]^∞`. -/
theorem claim_one_fubiniTree {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))}
    (w : Descriptive.InfSubNat) {C : Set (FubiniTree.Leaf (.node rootChildren))}
    (hCw : C ⊆ evalSet rootChildren A' w.enum)
    (hC : C ∉ FubiniTree.ideal (.node rootChildren)) :
    ∃ y ∈ Descriptive.infSubCube w, evalSet rootChildren A' y.enum ⊆ C := by
  let Inv (k : ℕ) (arr : ℕ → ℕ × ℕ × List ℕ) : Prop :=
    ∀ j < k,
      (arr j).1 < (arr j).2.1 ∧
      (0 < j → (arr (j - 1)).2.1 < (arr j).1) ∧
      (binDecode j ≠ [] →
        ∀ st : WalkState rootChildren,
          walkState rootChildren A' (w.enum ∘ seqToIdx arr) (binDecode j) = some st →
            (arr j).2.2 ≠ [] ∧
            walkState rootChildren A' w.enum (arr j).2.2 = some st ∧
            branchTarget A' w.enum C (arr j).2.2 st ∉ st.sub.ideal)
  let seq : (k : ℕ) → { arr : ℕ → ℕ × ℕ × List ℕ // Inv k arr } :=
    Nat.rec ⟨fun _ ↦ (0, 1, []), fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩ fun k ih ↦ by
      let arr := ih.1
      have hInv := ih.2
      have hk_step : ∃ val : ℕ × ℕ × List ℕ, Inv (k + 1) (Function.update arr k val) := by
        let mkStep (val : ℕ × ℕ × List ℕ) (hv1 : val.1 < val.2.1)
            (hv2 : 0 < k → (arr (k - 1)).2.1 < val.1)
            (hv3 : binDecode k ≠ [] → ∀ st : WalkState rootChildren,
              walkState rootChildren A' (w.enum ∘ seqToIdx (Function.update arr k val))
                (binDecode k) = some st →
              val.2.2 ≠ [] ∧ walkState rootChildren A' w.enum val.2.2 = some st ∧
                branchTarget A' w.enum C val.2.2 st ∉ st.sub.ideal) :
            Inv (k + 1) (Function.update arr k val) := by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjEq
          · obtain ⟨h1, h2, h3⟩ := hInv j hlt
            have hne : j ≠ k := hlt.ne
            have hne' : j - 1 ≠ k := by omega
            refine ⟨by rw [Function.update_of_ne hne]; exact h1,
              fun hjpos ↦ by
                rw [Function.update_of_ne hne, Function.update_of_ne hne']
                exact h2 hjpos,
              fun hnil st hws ↦ ?_⟩
            have hws' := walkState_update_lt (A' := A') w arr k val
              (by rw [binCode_binDecode_eq]; exact hlt : binCode (binDecode j) < k)
            rw [hws'] at hws
            rw [Function.update_of_ne hne]
            exact h3 hnil st hws
          · rw [hjEq]
            refine ⟨by rw [Function.update_self]; exact hv1, fun hk0 ↦ ?_, fun hnil st hws ↦ ?_⟩
            · rw [Function.update_self, Function.update_of_ne (show k - 1 ≠ k by omega)]
              exact hv2 hk0
            · rw [Function.update_self]
              exact hv3 hnil st hws
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact ⟨(0, 1, []), mkStep (0, 1, []) (by decide) (fun h0 ↦ absurd h0 (lt_irrefl 0))
            fun hnil ↦ absurd (by simp : binDecode 0 = []) hnil⟩
        · have hs_ne : binDecode k ≠ [] := binDecode_ne_nil_iff.mpr hkpos
          obtain ⟨prev, b, hpb⟩ := splitLast_aux (binDecode k) hs_ne
          let prevMax := (arr (k - 1)).2.1
          by_cases hprev : prev = []
          · subst hprev
            rw [List.nil_append] at hpb
            obtain ⟨a₀, ha₀, ha₀_pos⟩ :=
              exists_pos_branch_root (fun i ↦ w.le_enum i) hCw hC (prevMax + 1)
            let val : ℕ × ℕ × List ℕ := (2 * binCode [a₀], 2 * binCode [a₀] + 1, [a₀])
            have hlt_a : prevMax < 2 * binCode [a₀] := by
              have h1 : a₀ < binCode [a₀] := lt_binCode_of_mem (by simp)
              omega
            refine ⟨val, mkStep val (by dsimp [val]; omega) (fun _ ↦ hlt_a) fun _ st hws ↦ ?_⟩
            rw [← hpb, walkState_singleton, Option.some.injEq] at hws
            have hroot : rootStep rootChildren A' (w.enum ∘ seqToIdx (Function.update arr k val))
                b = rootStep rootChildren A' w.enum a₀ := by
              refine rootStep_congr_pair rootChildren A' ?_ ?_
              · have hbk : binCode [b] = k := by rw [hpb, binCode_binDecode_eq]
                rw [hbk, Function.comp_apply, seqToIdx_two_mul]; simp [val]
              · have hbk : binCode [b] = k := by rw [hpb, binCode_binDecode_eq]
                rw [hbk, Function.comp_apply, seqToIdx_two_mul_add_one]; simp [val]
            rw [hroot] at hws
            subst hws
            exact ⟨by simp [val], by simp [val, walkState_singleton], ha₀_pos⟩
          · have hk_prev : binCode prev < k := by
              calc
                binCode prev < binCode (prev ++ [b]) := binCode_lt_append (by simp)
                _ = k := by rw [hpb, binCode_binDecode_eq]
            have hk_prev_pos : 0 < binCode prev := by
              cases prev with
              | nil => exact absurd rfl hprev
              | cons c cs =>
                exact by simpa using binCode_lt_append (u := []) (v := c :: cs) (by simp)
            cases hws₀ : walkState rootChildren A' (w.enum ∘ seqToIdx arr) prev with
            | none =>
              let val : ℕ × ℕ × List ℕ := (prevMax + 1, prevMax + 2, [])
              refine ⟨val, mkStep val (by dsimp [val]; omega) (fun _ ↦ by dsimp [val]; omega)
                fun _ st hws ↦ ?_⟩
              rw [← hpb, walkState_append_singleton _ _ _ hprev b,
                walkState_update_lt w arr k val hk_prev, hws₀, Option.bind_none] at hws
              cases hws
            | some st₀ =>
              rcases st₀ with ⟨m₀, p₀, sub₀, hsub₀⟩
              cases sub₀ with
              | leaf =>
                let val : ℕ × ℕ × List ℕ := (prevMax + 1, prevMax + 2, [])
                refine ⟨val, mkStep val (by dsimp [val]; omega) (fun _ ↦ by dsimp [val]; omega)
                  fun _ st hws ↦ ?_⟩
                rw [← hpb, walkState_append_singleton _ _ _ hprev b,
                  walkState_update_lt w arr k val hk_prev, hws₀, Option.bind_some,
                  childStep_leaf] at hws
                cases hws
              | node g₀ =>
                have hws₀' : walkState rootChildren A' (w.enum ∘ seqToIdx arr)
                    (binDecode (binCode prev)) = some ⟨m₀, p₀, .node g₀, hsub₀⟩ := by
                  rwa [binDecode_binCode_eq]
                obtain ⟨hφ_ne, hφ_ws, hφ_pos⟩ :=
                  (hInv (binCode prev) hk_prev).2.2 (binDecode_ne_nil_iff.mpr hk_prev_pos) _ hws₀'
                let φ_prev := (arr (binCode prev)).2.2
                obtain ⟨b', hb'M, hb'_pos⟩ :=
                  exists_pos_branch_step (fun i ↦ w.le_enum i) hφ_ne hφ_ws hφ_pos (prevMax + 2)
                let val : ℕ × ℕ × List ℕ :=
                  (prevMax + 1, 2 * binCode (φ_prev ++ [b']) + 1, φ_prev ++ [b'])
                have hlt_b' : prevMax + 1 < 2 * binCode (φ_prev ++ [b']) + 1 := by
                  have h1 : b' < binCode (φ_prev ++ [b']) := lt_binCode_of_mem (by simp)
                  omega
                refine ⟨val, mkStep val (by dsimp [val]; exact hlt_b')
                  (fun _ ↦ by dsimp [val]; omega) fun _ st hws ↦ ?_⟩
                rw [← hpb, walkState_append_singleton _ _ _ hprev b,
                  walkState_update_lt w arr k val hk_prev, hws₀, Option.bind_some] at hws
                have hstepEq :
                    childStep rootChildren A' (w.enum ∘ seqToIdx (Function.update arr k val))
                      (prev ++ [b]) ⟨m₀, p₀, .node g₀, hsub₀⟩ =
                    childStep rootChildren A' w.enum (φ_prev ++ [b'])
                      ⟨m₀, p₀, .node g₀, hsub₀⟩ := by
                  refine childStep_congr rootChildren A' _ ?_
                  have hpbk : binCode (prev ++ [b]) = k := by rw [hpb, binCode_binDecode_eq]
                  rw [hpbk, Function.comp_apply, seqToIdx_two_mul_add_one]
                  simp [val]
                rw [hstepEq, childStep_node, Option.some.injEq] at hws
                subst hws
                have hws_w : walkState rootChildren A' w.enum (φ_prev ++ [b']) =
                    some ⟨m₀, p₀ ++ [nextChild A' w.enum (φ_prev ++ [b']) m₀ p₀ hsub₀],
                      g₀ (nextChild A' w.enum (φ_prev ++ [b']) m₀ p₀ hsub₀),
                      subtree_append_node hsub₀ _⟩ := by
                  rw [walkState_append_singleton _ _ _ hφ_ne b', hφ_ws, Option.bind_some,
                    childStep_node]
                exact ⟨by simp [val], hws_w, hb'_pos⟩
      exact ⟨Function.update arr k hk_step.choose, hk_step.choose_spec⟩
  let arrFinal (j : ℕ) : ℕ × ℕ × List ℕ := (seq (j + 1)).1 j
  have hagree : ∀ n m i, i < m → m ≤ n → (seq n).1 i = (seq m).1 i :=
    natRec_prefix_eq seq fun k i hi ↦ Function.update_of_ne hi.ne _ _
  have hfinal_eq : ∀ {j n}, j < n → (seq n).1 j = arrFinal j := fun {j n} hjn ↦
    hagree n (j + 1) j (Nat.lt_succ_self j) hjn
  have h1 : ∀ k, (arrFinal k).1 < (arrFinal k).2.1 := fun k ↦
    ((seq (k + 1)).2 k (Nat.lt_succ_self k)).1
  have h2 : ∀ k, (arrFinal k).2.1 < (arrFinal (k + 1)).1 := fun k ↦ by
    have hlt := ((seq (k + 2)).2 (k + 1) (Nat.lt_succ_self (k + 1))).2.1 (Nat.succ_pos k)
    simpa [arrFinal, hfinal_eq (by omega : k < k + 2)] using hlt
  let y : Descriptive.InfSubNat :=
    Descriptive.InfSubNat.ofStrictMono (fun i ↦ w.enum (seqToIdx arrFinal i))
      (w.strictMono_enum.comp (strictMono_seqToIdx arrFinal h1 h2))
  refine ⟨y, Descriptive.mem_infSubCube_iff.mpr (by rintro _ ⟨i, rfl⟩; exact w.enum_mem _), ?_⟩
  intro x hx
  obtain ⟨s, hs⟩ := mem_evalSet_iff.mp hx
  cases s with
  | nil => exact absurd rfl (evalRoot_ne_nil_of_eq_some hs)
  | cons c cs =>
    let k := binCode (c :: cs)
    have hy_eq : ∀ i ≤ 2 * k + 1, y.enum i = (w.enum ∘ seqToIdx (seq (k + 1)).1) i := fun i hi ↦ by
      simp only [y, Descriptive.InfSubNat.enum_ofStrictMono, Function.comp_apply, seqToIdx]
      rw [(hfinal_eq (by omega : i / 2 < k + 1)).symm]
    rw [evalRoot_congr_lt (c :: cs) hy_eq, evalRoot_eq_some_iff] at hs
    rcases hs with ⟨m, p, hsub, hws, rfl⟩
    have hk_pos : 0 < k := binDecode_ne_nil_iff.mp (by rw [binDecode_binCode_eq]; simp)
    have hws' : walkState rootChildren A' (w.enum ∘ seqToIdx (seq (k + 1)).1) (binDecode k) =
        some ⟨m, p, .leaf, hsub⟩ := by
      rwa [binDecode_binCode_eq]
    obtain ⟨_, _, hpos⟩ :=
      ((seq (k + 1)).2 k (Nat.lt_succ_self k)).2.2 (binDecode_ne_nil_iff.mpr hk_pos) _ hws'
    change branchTarget A' w.enum C ((seq (k + 1)).1 k).2.2 ⟨m, p, .leaf, hsub⟩ ∉
        FubiniTree.ideal .leaf at hpos
    rw [FubiniTree.mem_ideal_leaf_iff] at hpos
    obtain ⟨⟨⟩, hmem⟩ := Set.nonempty_iff_ne_empty.mpr hpos
    exact (mem_branchTarget_iff.mp hmem).1

/-- **Tree-indexed Claim 2**: if `evalSet rootChildren A' w.enum ⊆ boolToSet x` and each
`boolToSet x ∩ A' m` lies in `FubiniTree.ideal (.node rootChildren)`, then there exists
`y ∈ [w]^∞` splitting both inside and outside `boolToSet x` with positive `ideal`-measure. -/
theorem claim_two_fubiniTree {rootChildren : ℕ → FubiniTree}
    {A' : ℕ → Set (FubiniTree.Leaf (.node rootChildren))}
    (hA' : ∀ m : ℕ, A' m ∉ FubiniTree.ideal (.node rootChildren))
    (w : Descriptive.InfSubNat) (x : FubiniTree.Leaf (.node rootChildren) → Bool)
    (hx_small : ∀ m : ℕ, boolToSet x ∩ A' m ∈ FubiniTree.ideal (.node rootChildren))
    (hwx : evalSet rootChildren A' w.enum ⊆ boolToSet x) :
    ∃ y ∈ Descriptive.infSubCube w,
      evalSet rootChildren A' y.enum ∩ boolToSet x ∉ FubiniTree.ideal (.node rootChildren) ∧
      evalSet rootChildren A' y.enum \ boolToSet x ∉ FubiniTree.ideal (.node rootChildren) := by
  let Inv (k : ℕ) (arr : ℕ → ℕ × ℕ × List ℕ) : Prop :=
    ∀ j < k,
      (arr j).1 < (arr j).2.1 ∧
      (0 < j → (arr (j - 1)).2.1 < (arr j).1) ∧
      (∀ a₀ rest, binDecode j = a₀ :: rest →
        (a₀ % 2 = 0 → ∀ st : WalkState rootChildren,
          walkState rootChildren A' (w.enum ∘ seqToIdx arr) (binDecode j) = some st →
            (arr j).2.2 ≠ [] ∧ walkState rootChildren A' w.enum (arr j).2.2 = some st) ∧
        (a₀ % 2 = 1 → ∀ st : WalkState rootChildren,
          walkState rootChildren A' (w.enum ∘ seqToIdx arr) (binDecode j) = some st →
            leafSection (boolToSet x ∩ A' st.m) st.path st.hsub ∈ st.sub.ideal))
  let seq : (k : ℕ) → { arr : ℕ → ℕ × ℕ × List ℕ // Inv k arr } :=
    Nat.rec ⟨fun _ ↦ (0, 1, []), fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩ fun k ih ↦ by
      let arr := ih.1
      have hInv := ih.2
      have hk_step : ∃ val : ℕ × ℕ × List ℕ, Inv (k + 1) (Function.update arr k val) := by
        let mkStep (val : ℕ × ℕ × List ℕ) (hv1 : val.1 < val.2.1)
            (hv2 : 0 < k → (arr (k - 1)).2.1 < val.1)
            (hv3 : ∀ a₀ rest, binDecode k = a₀ :: rest →
              (a₀ % 2 = 0 → ∀ st : WalkState rootChildren,
                walkState rootChildren A' (w.enum ∘ seqToIdx (Function.update arr k val))
                  (binDecode k) = some st →
                val.2.2 ≠ [] ∧ walkState rootChildren A' w.enum val.2.2 = some st) ∧
              (a₀ % 2 = 1 → ∀ st : WalkState rootChildren,
                walkState rootChildren A' (w.enum ∘ seqToIdx (Function.update arr k val))
                  (binDecode k) = some st →
                leafSection (boolToSet x ∩ A' st.m) st.path st.hsub ∈ st.sub.ideal)) :
            Inv (k + 1) (Function.update arr k val) := by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjEq
          · obtain ⟨h1, h2, h3⟩ := hInv j hlt
            have hne : j ≠ k := hlt.ne
            have hne' : j - 1 ≠ k := by omega
            refine ⟨by rw [Function.update_of_ne hne]; exact h1,
              fun hjpos ↦ by
                rw [Function.update_of_ne hne, Function.update_of_ne hne']
                exact h2 hjpos,
              fun a₀ rest hdec ↦ ?_⟩
            have hws' := walkState_update_lt (A' := A') w arr k val
              (by rw [binCode_binDecode_eq]; exact hlt : binCode (binDecode j) < k)
            obtain ⟨he, ho⟩ := h3 a₀ rest hdec
            exact ⟨fun hev st hws ↦ by
                rw [hws'] at hws
                rw [Function.update_of_ne hne]
                exact he hev st hws,
              fun hod st hws ↦ by rw [hws'] at hws; exact ho hod st hws⟩
          · rw [hjEq]
            refine ⟨by rw [Function.update_self]; exact hv1, fun hk0 ↦ ?_, fun a₀ rest hdec ↦ ?_⟩
            · rw [Function.update_self, Function.update_of_ne (show k - 1 ≠ k by omega)]
              exact hv2 hk0
            · obtain ⟨he, ho⟩ := hv3 a₀ rest hdec
              exact ⟨fun hev st hws ↦ by rw [Function.update_self]; exact he hev st hws, ho⟩
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact ⟨(0, 1, []), mkStep (0, 1, []) (by decide) (fun h0 ↦ absurd h0 (lt_irrefl 0))
            fun a₀ rest hdec ↦ by simp at hdec⟩
        · have hs_ne : binDecode k ≠ [] := binDecode_ne_nil_iff.mpr hkpos
          obtain ⟨prev, b, hpb⟩ := splitLast_aux (binDecode k) hs_ne
          let prevMax := (arr (k - 1)).2.1
          cases hdec_k : binDecode k with
          | nil => exact absurd hdec_k hs_ne
          | cons a₀ rest =>
            by_cases ha₀ : a₀ % 2 = 0
            · by_cases hprev : prev = []
              · subst hprev
                rw [List.nil_append] at hpb
                let a₀' := prevMax + 1
                let val : ℕ × ℕ × List ℕ := (2 * binCode [a₀'], 2 * binCode [a₀'] + 1, [a₀'])
                have hlt_a' : prevMax < 2 * binCode [a₀'] := by
                  have h1 : a₀' < binCode [a₀'] := lt_binCode_of_mem (by simp)
                  omega
                refine ⟨val, mkStep val (by dsimp [val]; omega) (fun _ ↦ hlt_a')
                  fun a₁ r₁ hdec₁ ↦ ?_⟩
                rw [hdec_k, List.cons.injEq] at hdec₁
                rcases hdec₁ with ⟨rfl, rfl⟩
                refine ⟨fun _ st hws ↦ ?_, fun hod _ _ ↦ by omega⟩
                rw [← hpb, walkState_singleton, Option.some.injEq] at hws
                have hroot : rootStep rootChildren A'
                    (w.enum ∘ seqToIdx (Function.update arr k val)) b =
                    rootStep rootChildren A' w.enum a₀' := by
                  refine rootStep_congr_pair rootChildren A' ?_ ?_
                  · have hbk : binCode [b] = k := by rw [hpb, binCode_binDecode_eq]
                    rw [hbk, Function.comp_apply, seqToIdx_two_mul]; simp [val]
                  · have hbk : binCode [b] = k := by rw [hpb, binCode_binDecode_eq]
                    rw [hbk, Function.comp_apply, seqToIdx_two_mul_add_one]; simp [val]
                rw [hroot] at hws
                subst hws
                exact ⟨by simp [val], by simp [val, walkState_singleton]⟩
              · have hk_prev : binCode prev < k := by
                  calc
                    binCode prev < binCode (prev ++ [b]) := binCode_lt_append (by simp)
                    _ = k := by rw [hpb, binCode_binDecode_eq]
                obtain ⟨c₀, cs, hprev_eq⟩ := List.exists_cons_of_ne_nil hprev
                have hc₀_eq : c₀ = a₀ := by
                  have hEq : c₀ :: (cs ++ [b]) = a₀ :: rest := by
                    rw [← List.cons_append, ← hprev_eq, hpb, hdec_k]
                  exact (List.cons.inj hEq).1
                subst hc₀_eq
                cases hws₀ : walkState rootChildren A' (w.enum ∘ seqToIdx arr) prev with
                | none =>
                  let val : ℕ × ℕ × List ℕ := (prevMax + 1, prevMax + 2, [])
                  refine ⟨val, mkStep val (by dsimp [val]; omega)
                    (fun _ ↦ by dsimp [val]; omega) fun a₁ r₁ hdec₁ ↦ ?_⟩
                  rw [hdec_k, List.cons.injEq] at hdec₁
                  rcases hdec₁ with ⟨rfl, rfl⟩
                  refine ⟨fun _ st hws ↦ ?_, fun hod _ _ ↦ by omega⟩
                  rw [← hpb, walkState_append_singleton _ _ _ hprev b,
                    walkState_update_lt w arr k val hk_prev, hws₀, Option.bind_none] at hws
                  cases hws
                | some st₀ =>
                  rcases st₀ with ⟨m₀, p₀, sub₀, hsub₀⟩
                  cases sub₀ with
                  | leaf =>
                    let val : ℕ × ℕ × List ℕ := (prevMax + 1, prevMax + 2, [])
                    refine ⟨val, mkStep val (by dsimp [val]; omega)
                      (fun _ ↦ by dsimp [val]; omega) fun a₁ r₁ hdec₁ ↦ ?_⟩
                    rw [hdec_k, List.cons.injEq] at hdec₁
                    rcases hdec₁ with ⟨rfl, rfl⟩
                    refine ⟨fun _ st hws ↦ ?_, fun hod _ _ ↦ by omega⟩
                    rw [← hpb, walkState_append_singleton _ _ _ hprev b,
                      walkState_update_lt w arr k val hk_prev, hws₀, Option.bind_some,
                      childStep_leaf] at hws
                    cases hws
                  | node g₀ =>
                    have hws₀' : walkState rootChildren A' (w.enum ∘ seqToIdx arr)
                        (binDecode (binCode prev)) = some ⟨m₀, p₀, .node g₀, hsub₀⟩ := by
                      rwa [binDecode_binCode_eq]
                    have hdec_prev : binDecode (binCode prev) = c₀ :: cs := by
                      rw [binDecode_binCode_eq, hprev_eq]
                    obtain ⟨hφ_ne, hφ_ws⟩ :=
                      ((hInv (binCode prev) hk_prev).2.2 c₀ cs hdec_prev).1 ha₀ _ hws₀'
                    let φ_prev := (arr (binCode prev)).2.2
                    let b' := prevMax + 2
                    let val : ℕ × ℕ × List ℕ :=
                      (prevMax + 1, 2 * binCode (φ_prev ++ [b']) + 1, φ_prev ++ [b'])
                    have hlt_b' : prevMax + 1 < 2 * binCode (φ_prev ++ [b']) + 1 := by
                      have h1 : b' < binCode (φ_prev ++ [b']) := lt_binCode_of_mem (by simp)
                      omega
                    refine ⟨val, mkStep val (by dsimp [val]; exact hlt_b')
                      (fun _ ↦ by dsimp [val]; omega) fun a₁ r₁ hdec₁ ↦ ?_⟩
                    rw [hdec_k, List.cons.injEq] at hdec₁
                    rcases hdec₁ with ⟨rfl, rfl⟩
                    refine ⟨fun _ st hws ↦ ?_, fun hod _ _ ↦ by omega⟩
                    rw [← hpb, walkState_append_singleton _ _ _ hprev b,
                      walkState_update_lt w arr k val hk_prev, hws₀, Option.bind_some] at hws
                    have hstepEq :
                        childStep rootChildren A' (w.enum ∘ seqToIdx (Function.update arr k val))
                          (prev ++ [b]) ⟨m₀, p₀, .node g₀, hsub₀⟩ =
                        childStep rootChildren A' w.enum (φ_prev ++ [b'])
                          ⟨m₀, p₀, .node g₀, hsub₀⟩ := by
                      refine childStep_congr rootChildren A' _ ?_
                      have hpbk : binCode (prev ++ [b]) = k := by rw [hpb, binCode_binDecode_eq]
                      rw [hpbk, Function.comp_apply, seqToIdx_two_mul_add_one]
                      simp [val]
                    rw [hstepEq] at hws
                    have hws_w : walkState rootChildren A' w.enum (φ_prev ++ [b']) = some st := by
                      rw [walkState_append_singleton _ _ _ hφ_ne b', hφ_ws, Option.bind_some]
                      exact hws
                    exact ⟨by simp [val], hws_w⟩
            · have ha₁ : a₀ % 2 = 1 := by omega
              by_cases hprev : prev = []
              · subst hprev
                rw [List.nil_append] at hpb
                let m := w.enum (prevMax + 1)
                let Bad : Set ℕ :=
                  {n : ℕ | {y : (rootChildren n).Leaf | ⟨n, y⟩ ∈ boolToSet x ∩ A' m} ∉
                    (rootChildren n).ideal}
                have hBad_fin : Bad.Finite := (FubiniTree.mem_ideal_node_iff).mp (hx_small m)
                let M := hBad_fin.toFinset.sup id + 1
                let val : ℕ × ℕ × List ℕ := (prevMax + 1, max (prevMax + 2) M, [])
                refine ⟨val, mkStep val (by dsimp [val]; omega)
                  (fun _ ↦ by dsimp [val]; omega) fun a₁ r₁ hdec₁ ↦ ?_⟩
                rw [hdec_k, List.cons.injEq] at hdec₁
                rcases hdec₁ with ⟨rfl, rfl⟩
                refine ⟨fun hev _ _ ↦ by omega, fun _ st hws ↦ ?_⟩
                rw [← hpb, walkState_singleton, rootStep_eq_mk, Option.some.injEq] at hws
                subst hws
                have hbk : binCode [b] = k := by rw [hpb, binCode_binDecode_eq]
                let u := w.enum ∘ seqToIdx (Function.update arr k val)
                have hm_eq : u (2 * binCode [b]) = m := by
                  dsimp only [u]
                  rw [hbk, Function.comp_apply, seqToIdx_two_mul]; simp [val, m]
                have hn₀_ge : M ≤ rootChild rootChildren A' u b := by
                  have h1 : u (2 * binCode [b] + 1) ≤ rootChild rootChildren A' u b :=
                    le_rootChild rootChildren A' u b
                  have h2 : val.2.1 ≤ u (2 * binCode [b] + 1) := by
                    dsimp only [u]
                    rw [hbk, Function.comp_apply, seqToIdx_two_mul_add_one]
                    simpa [val] using w.le_enum val.2.1
                  exact (le_max_right (prevMax + 2) M).trans (h2.trans h1)
                have hn₀_not : rootChild rootChildren A' u b ∉ Bad := fun hmem ↦ by
                  have hle : rootChild rootChildren A' u b ≤ hBad_fin.toFinset.sup id :=
                    Finset.le_sup (f := id) (hBad_fin.mem_toFinset.mpr hmem)
                  omega
                have hEq :
                    leafSection (boolToSet x ∩ A' (u (2 * binCode [b])))
                      [rootChild rootChildren A' u b]
                      (subtree_singleton_node rootChildren (rootChild rootChildren A' u b)) =
                    {y : (rootChildren (rootChild rootChildren A' u b)).Leaf |
                      ⟨rootChild rootChildren A' u b, y⟩ ∈ boolToSet x ∩ A' m} := by
                  ext y
                  rw [mem_leafSection_iff, hm_eq, prependPath_singleton_root]
                  rfl
                exact hEq ▸ not_not.mp hn₀_not
              · have hk_prev : binCode prev < k := by
                  calc
                    binCode prev < binCode (prev ++ [b]) := binCode_lt_append (by simp)
                    _ = k := by rw [hpb, binCode_binDecode_eq]
                obtain ⟨c₀, cs, hprev_eq⟩ := List.exists_cons_of_ne_nil hprev
                have hc₀_eq : c₀ = a₀ := by
                  have hEq : c₀ :: (cs ++ [b]) = a₀ :: rest := by
                    rw [← List.cons_append, ← hprev_eq, hpb, hdec_k]
                  exact (List.cons.inj hEq).1
                subst hc₀_eq
                cases hws₀ : walkState rootChildren A' (w.enum ∘ seqToIdx arr) prev with
                | none =>
                  let val : ℕ × ℕ × List ℕ := (prevMax + 1, prevMax + 2, [])
                  refine ⟨val, mkStep val (by dsimp [val]; omega)
                    (fun _ ↦ by dsimp [val]; omega) fun a₁ r₁ hdec₁ ↦ ?_⟩
                  rw [hdec_k, List.cons.injEq] at hdec₁
                  rcases hdec₁ with ⟨rfl, rfl⟩
                  refine ⟨fun hev _ _ ↦ by omega, fun _ st hws ↦ ?_⟩
                  rw [← hpb, walkState_append_singleton _ _ _ hprev b,
                    walkState_update_lt w arr k val hk_prev, hws₀, Option.bind_none] at hws
                  cases hws
                | some st₀ =>
                  rcases st₀ with ⟨m₀, p₀, sub₀, hsub₀⟩
                  cases sub₀ with
                  | leaf =>
                    let val : ℕ × ℕ × List ℕ := (prevMax + 1, prevMax + 2, [])
                    refine ⟨val, mkStep val (by dsimp [val]; omega)
                      (fun _ ↦ by dsimp [val]; omega) fun a₁ r₁ hdec₁ ↦ ?_⟩
                    rw [hdec_k, List.cons.injEq] at hdec₁
                    rcases hdec₁ with ⟨rfl, rfl⟩
                    refine ⟨fun hev _ _ ↦ by omega, fun _ st hws ↦ ?_⟩
                    rw [← hpb, walkState_append_singleton _ _ _ hprev b,
                      walkState_update_lt w arr k val hk_prev, hws₀, Option.bind_some,
                      childStep_leaf] at hws
                    cases hws
                  | node g₀ =>
                    have hws₀' : walkState rootChildren A' (w.enum ∘ seqToIdx arr)
                        (binDecode (binCode prev)) = some ⟨m₀, p₀, .node g₀, hsub₀⟩ := by
                      rwa [binDecode_binCode_eq]
                    have hdec_prev : binDecode (binCode prev) = c₀ :: cs := by
                      rw [binDecode_binCode_eq, hprev_eq]
                    have hp₀_mem :=
                      ((hInv (binCode prev) hk_prev).2.2 c₀ cs hdec_prev).2 ha₁ _ hws₀'
                    let Bad : Set ℕ :=
                      {n : ℕ | {y : (g₀ n).Leaf |
                        ⟨n, y⟩ ∈ leafSection (boolToSet x ∩ A' m₀) p₀ hsub₀} ∉ (g₀ n).ideal}
                    have hBad_fin : Bad.Finite := (FubiniTree.mem_ideal_node_iff).mp hp₀_mem
                    let M := hBad_fin.toFinset.sup id + 1
                    let val : ℕ × ℕ × List ℕ := (prevMax + 1, max (prevMax + 2) M, [])
                    refine ⟨val, mkStep val (by dsimp [val]; omega)
                      (fun _ ↦ by dsimp [val]; omega) fun a₁ r₁ hdec₁ ↦ ?_⟩
                    rw [hdec_k, List.cons.injEq] at hdec₁
                    rcases hdec₁ with ⟨rfl, rfl⟩
                    refine ⟨fun hev _ _ ↦ by omega, fun _ st hws ↦ ?_⟩
                    rw [← hpb, walkState_append_singleton _ _ _ hprev b,
                      walkState_update_lt w arr k val hk_prev, hws₀, Option.bind_some,
                      childStep_node, Option.some.injEq] at hws
                    subst hws
                    let u := w.enum ∘ seqToIdx (Function.update arr k val)
                    have hpbk : binCode (prev ++ [b]) = k := by rw [hpb, binCode_binDecode_eq]
                    have hn_ge : M ≤ nextChild A' u (prev ++ [b]) m₀ p₀ hsub₀ := by
                      have h1 := le_nextChild A' u (prev ++ [b]) m₀ p₀ hsub₀
                      have h2 : val.2.1 ≤ u (2 * binCode (prev ++ [b]) + 1) := by
                        dsimp only [u]
                        rw [hpbk, Function.comp_apply, seqToIdx_two_mul_add_one]
                        simpa [val] using w.le_enum val.2.1
                      exact (le_max_right (prevMax + 2) M).trans (h2.trans h1)
                    have hn_not : nextChild A' u (prev ++ [b]) m₀ p₀ hsub₀ ∉ Bad := fun hmem ↦ by
                      have hle : nextChild A' u (prev ++ [b]) m₀ p₀ hsub₀ ≤
                          hBad_fin.toFinset.sup id :=
                        Finset.le_sup (f := id) (hBad_fin.mem_toFinset.mpr hmem)
                      omega
                    rw [leafSection_append_singleton (boolToSet x ∩ A' m₀) p₀ hsub₀ _]
                    exact not_not.mp hn_not
      exact ⟨Function.update arr k hk_step.choose, hk_step.choose_spec⟩
  let arrFinal (j : ℕ) : ℕ × ℕ × List ℕ := (seq (j + 1)).1 j
  have hagree : ∀ n m i, i < m → m ≤ n → (seq n).1 i = (seq m).1 i :=
    natRec_prefix_eq seq fun k i hi ↦ Function.update_of_ne hi.ne _ _
  have hfinal_eq : ∀ {j n}, j < n → (seq n).1 j = arrFinal j := fun {j n} hjn ↦
    hagree n (j + 1) j (Nat.lt_succ_self j) hjn
  have h1 : ∀ k, (arrFinal k).1 < (arrFinal k).2.1 := fun k ↦
    ((seq (k + 1)).2 k (Nat.lt_succ_self k)).1
  have h2 : ∀ k, (arrFinal k).2.1 < (arrFinal (k + 1)).1 := fun k ↦ by
    have hlt := ((seq (k + 2)).2 (k + 1) (Nat.lt_succ_self (k + 1))).2.1 (Nat.succ_pos k)
    simpa [arrFinal, hfinal_eq (by omega : k < k + 2)] using hlt
  let y : Descriptive.InfSubNat :=
    Descriptive.InfSubNat.ofStrictMono (fun i ↦ w.enum (seqToIdx arrFinal i))
      (w.strictMono_enum.comp (strictMono_seqToIdx arrFinal h1 h2))
  refine ⟨y, Descriptive.mem_infSubCube_iff.mpr (by rintro _ ⟨i, rfl⟩; exact w.enum_mem _), ?_, ?_⟩
  · refine evalSet_subset_notMem_ideal (A' := A') (fun i ↦ y.le_enum i)
      (Set.infinite_of_injective_forall_mem (f := fun r : ℕ ↦ 2 * r)
        (s := {a₀ : ℕ | a₀ % 2 = 0}) (fun _ _ h ↦ by dsimp only at h; omega)
        fun r ↦ (by omega : (2 * r) % 2 = 0)) fun a₀ ha₀ rest l hl ↦ ?_
    refine ⟨mem_evalSet_iff.mpr ⟨a₀ :: rest, hl⟩, hwx (mem_evalSet_iff.mpr ?_)⟩
    let k := binCode (a₀ :: rest)
    have hy_eq : ∀ i ≤ 2 * k + 1, y.enum i = (w.enum ∘ seqToIdx (seq (k + 1)).1) i :=
      fun i hi ↦ by
        simp only [y, Descriptive.InfSubNat.enum_ofStrictMono, Function.comp_apply, seqToIdx]
        rw [(hfinal_eq (by omega : i / 2 < k + 1)).symm]
    rw [evalRoot_congr_lt (a₀ :: rest) hy_eq, evalRoot_eq_some_iff] at hl
    rcases hl with ⟨m, p, hsub, hws, rfl⟩
    have hws' : walkState rootChildren A' (w.enum ∘ seqToIdx (seq (k + 1)).1) (binDecode k) =
        some ⟨m, p, .leaf, hsub⟩ := by
      rwa [binDecode_binCode_eq]
    obtain ⟨_, hφ_ws⟩ :=
      (((seq (k + 1)).2 k (Nat.lt_succ_self k)).2.2 a₀ rest
        (binDecode_binCode_eq (a₀ :: rest))).1 ha₀ _ hws'
    exact ⟨((seq (k + 1)).1 k).2.2, evalRoot_eq_some_of_walkState hφ_ws⟩
  · refine evalSet_subset_notMem_ideal (A' := A') (fun i ↦ y.le_enum i)
      (Set.infinite_of_injective_forall_mem (f := fun r : ℕ ↦ 2 * r + 1)
        (s := {a₀ : ℕ | a₀ % 2 = 1}) (fun _ _ h ↦ by dsimp only at h; omega)
        fun r ↦ (by omega : (2 * r + 1) % 2 = 1)) fun a₀ ha₀ rest l hl ↦ ?_
    refine ⟨mem_evalSet_iff.mpr ⟨a₀ :: rest, hl⟩, fun hlx ↦ ?_⟩
    let k := binCode (a₀ :: rest)
    have hy_eq : ∀ i ≤ 2 * k + 1, y.enum i = (w.enum ∘ seqToIdx (seq (k + 1)).1) i :=
      fun i hi ↦ by
        simp only [y, Descriptive.InfSubNat.enum_ofStrictMono, Function.comp_apply, seqToIdx]
        rw [(hfinal_eq (by omega : i / 2 < k + 1)).symm]
    rw [evalRoot_congr_lt (a₀ :: rest) hy_eq] at hl
    obtain ⟨m, p, hsub, hws, rfl⟩ := evalRoot_eq_some_iff.mp hl
    have hnot_ideal : leafSection (A' m) p hsub ∉ FubiniTree.ideal .leaf :=
      walkState_notMem_ideal hA' _ hws
    rw [FubiniTree.mem_ideal_leaf_iff] at hnot_ideal
    obtain ⟨⟨⟩, hlA⟩ := Set.nonempty_iff_ne_empty.mpr hnot_ideal
    have hws' : walkState rootChildren A' (w.enum ∘ seqToIdx (seq (k + 1)).1) (binDecode k) =
        some ⟨m, p, .leaf, hsub⟩ := by
      rwa [binDecode_binCode_eq]
    have hsmall := (((seq (k + 1)).2 k (Nat.lt_succ_self k)).2.2 a₀ rest
      (binDecode_binCode_eq (a₀ :: rest))).2 ha₀ _ hws'
    change leafSection (boolToSet x ∩ A' m) p hsub ∈ FubiniTree.ideal .leaf at hsmall
    rw [FubiniTree.mem_ideal_leaf_iff] at hsmall
    have hmem_leaf : () ∈ leafSection (boolToSet x ∩ A' m) p hsub := ⟨hlx, hlA⟩
    rw [hsmall] at hmem_leaf
    exact hmem_leaf

/-! ### 4. Theorem 3(4) and combined Theorem 3 -/

/-- No Dedekind-infinite `t.ideal`-MAD family belongs to a good Ramsey pointclass `Γ`, for any
`t : FubiniTree`. -/
theorem no_dedekindInfinite_fubiniTreeMad_of_ramsey {Γ : Pointclass.{0}}
    (hΓ : IsGoodPointclass Γ) (hR : PointclassHasRamseyProperty Γ) (t : FubiniTree)
    (𝒜 : Set (t.Leaf → Bool)) (hInf : IsDedekindInfinite 𝒜)
    (hMad : IsIdealMadFamily t.ideal 𝒜) : ¬ Γ 𝒜 := by
  cases t with
  | leaf =>
    intro _
    have _ : Finite (FubiniTree.Leaf .leaf → Bool) := inferInstanceAs (Finite (Unit → Bool))
    exact Set.Finite.not_infinite (Set.toFinite 𝒜) (isDedekindInfinite_iff_infinite.mp hInf)
  | node rootChildren =>
    intro hΓ𝒜
    have _ : PolishSpace ((FubiniTree.node rootChildren).Leaf → Bool) :=
      TauCeti.polishSpace_pi_of_discreteTopology
    obtain ⟨seq_sub, hseq_inj⟩ := isDedekindInfinite_iff.mp hInf
    let seq : ℕ → (FubiniTree.node rootChildren).Leaf → Bool := fun m ↦ (seq_sub m).1
    have hseq_mem : ∀ m, seq m ∈ 𝒜 := fun m ↦ (seq_sub m).2
    have hinj : Function.Injective seq := fun m n hEq ↦ hseq_inj (Subtype.ext hEq)
    let A' := disjointifyIdealSeq seq
    have hA' : ∀ m, A' m ∉ FubiniTree.ideal (.node rootChildren) :=
      disjointifyIdealSeq_notMem hMad hseq_mem hinj
    obtain ⟨eS, heS⟩ := exists_surjective_nat ((FubiniTree.node rootChildren).Leaf)
    let Q : Set (Descriptive.InfSubNat × ((FubiniTree.node rootChildren).Leaf → Bool)) :=
      ⋂ n : ℕ, (fun p ↦ (setToBool (evalSet rootChildren A' p.1.enum) (eS n), p.2 (eS n))) ⁻¹'
        {q : Bool × Bool | q.1 = true → q.2 = true}
    have hQ : Γ Q := hΓ.iInter_mem fun n ↦ hΓ.preimage_mem
      (((continuous_apply (eS n)).comp ((continuous_evalSetMap rootChildren A').comp
        continuous_fst)).prodMk ((continuous_apply (eS n)).comp continuous_snd))
      (hΓ.clopen_mem (isClopen_discrete _))
    let P : Set Descriptive.InfSubNat :=
      {z : Descriptive.InfSubNat | ∃ x ∈ 𝒜, evalSet rootChildren A' z.enum ⊆ boolToSet x}
    have hP_eq : Prod.fst '' ((Set.univ ×ˢ 𝒜) ∩ Q) = P := by
      ext z
      constructor
      · rintro ⟨⟨_, x⟩, ⟨⟨_, hx⟩, hs⟩, rfl⟩
        refine ⟨x, hx, fun s h ↦ ?_⟩
        obtain ⟨n, rfl⟩ := heS s
        exact mem_boolToSet_iff.mpr (Set.mem_iInter.mp hs n ((setToBool_eq_true_iff _ _).mpr h))
      · rintro ⟨x, hx, hs⟩
        refine ⟨(z, x), ⟨⟨trivial, hx⟩, Set.mem_iInter.mpr fun n ↦ ?_⟩, rfl⟩
        exact show setToBool (evalSet rootChildren A' z.enum) (eS n) = true → x (eS n) = true from
          fun h ↦ mem_boolToSet_iff.mp (hs ((setToBool_eq_true_iff _ _).mp h))
    have hP : Γ P :=
      hP_eq ▸ hΓ.image_mem continuous_fst (hΓ.inter_mem (hΓ.prod_mem hΓ.univ_mem hΓ𝒜) hQ)
    obtain ⟨w, hw⟩ := hasRamseyProperty_iff.mp ((pointclassHasRamseyProperty_iff.mp hR) P hP)
    obtain ⟨x, hx𝒜, hwx⟩ := hMad.exists_inter_notMem (evalSet_notMem_ideal fun i ↦ w.le_enum i)
    obtain ⟨w₁, hw₁, hw₁x⟩ := claim_one_fubiniTree w Set.inter_subset_left hwx
    rcases hw with hsub | hdisj
    · obtain ⟨y, hy, hy1, hy2⟩ :=
        claim_two_fubiniTree hA' w₁ x (evalSet_inter_seq_mem_ideal hMad hseq_mem hinj w₁ hx𝒜
          (hw₁x.trans Set.inter_subset_right)) (hw₁x.trans Set.inter_subset_right)
      have hy_mem : y ∈ Descriptive.infSubCube w := Descriptive.mem_infSubCube_iff.mpr
        ((Descriptive.mem_infSubCube_iff.mp hy).trans (Descriptive.mem_infSubCube_iff.mp hw₁))
      obtain ⟨x', hx'𝒜, hyx'⟩ := hsub hy_mem
      have hne : x' ≠ x := fun hEq ↦ hy2 (FubiniTree.ideal (.node rootChildren) |>.subset_mem
        (Set.sdiff_subset_iff.mpr (Set.subset_union_of_subset_left (hEq ▸ hyx') ∅))
        (FubiniTree.ideal (.node rootChildren)).empty_mem)
      exact hy1 ((FubiniTree.ideal (.node rootChildren)).subset_mem
        (Set.inter_subset_inter_left _ hyx')
        (hMad.isIdealAlmostDisjoint.inter_mem_ideal hx'𝒜 hx𝒜 hne))
    · exact Set.disjoint_left.mp hdisj hw₁ ⟨x, hx𝒜, hw₁x.trans Set.inter_subset_right⟩

/-- **Theorem 3(4) (`mybibtex.tex:171`)**: if `Γ` is a good pointclass and every set in `Γ` has the
Ramsey property, then for every countable ordinal `α < ω₁` there is no Dedekind-infinite
`finAlphaIdeal α`-MAD family in `Γ`. -/
theorem no_dedekindInfinite_finAlphaMad_of_ramsey {Γ : Pointclass.{0}}
    (hΓ : IsGoodPointclass Γ) (hR : PointclassHasRamseyProperty Γ) {α : Ordinal.{0}}
    (_hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) (𝒜 : Set (FinAlphaSpace α → Bool))
    (hInf : IsDedekindInfinite 𝒜) (hMad : IsIdealMadFamily (finAlphaIdeal α) 𝒜) : ¬ Γ 𝒜 := by
  rw [finAlphaIdeal_def] at hMad
  exact no_dedekindInfinite_fubiniTreeMad_of_ramsey hΓ hR (finAlphaTree α) 𝒜 hInf hMad

/-- **Analytic corollary of Theorem 3(4)**: for every countable ordinal `α < ω₁`, there is no
analytic `finAlphaIdeal α`-MAD family. -/
theorem no_analytic_finAlphaMadFamily {α : Ordinal.{0}}
    (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) (𝒜 : Set (FinAlphaSpace α → Bool))
    (hMad : IsIdealMadFamily (finAlphaIdeal α) 𝒜) : ¬ MeasureTheory.AnalyticSet 𝒜 :=
  no_dedekindInfinite_finAlphaMad_of_ramsey IsGoodPointclass.isGoodPointclass_analyticSet
    pointclassHasRamseyProperty_analyticSet hα 𝒜 hMad.isDedekindInfinite hMad

/-- Joint non-vacuity check: for every `0 < α < ω₁`, `finAlphaIdeal α`-MAD families exist under
standard Lean axioms, and none of them is analytic. -/
theorem exists_finAlphaMadFamily_not_analytic {α : Ordinal.{0}} (h0 : 0 < α)
    (hα : α < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    ∃ 𝒜 : Set (FinAlphaSpace α → Bool),
      IsIdealMadFamily (finAlphaIdeal α) 𝒜 ∧ ¬ MeasureTheory.AnalyticSet 𝒜 := by
  obtain ⟨𝒜, _, hMad⟩ := exists_isIdealMadFamily_finAlphaIdeal h0 hα
  exact ⟨𝒜, hMad, no_analytic_finAlphaMadFamily hα 𝒜 hMad⟩

/-- **Theorem 3 (`mybibtex.tex:163-173`, combined)**: if `Γ` is a good pointclass and every set in
`Γ` has the Ramsey property, then:
1. there is no Vitali set and no Hamel basis in `Γ`;
2. there is no maximal independent family in `Γ`;
3. there is no Dedekind-infinite `edIdeal`-MAD or `edFinIdeal`-MAD family in `Γ`; and
4. for each `α < ω₁`, there is no Dedekind-infinite `finAlphaIdeal α`-MAD family in `Γ`. -/
theorem further_results {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    (hR : PointclassHasRamseyProperty Γ) :
    (∀ V : Set ℝ, Descriptive.IsVitaliSet V → ¬ Γ V) ∧
      (∀ B : Set ℝ, IsHamelBasis B → ¬ Γ B) ∧
      (∀ ℱ : Set Descriptive.InfSubNat, IsMaximalIndependentFamily ℱ → ¬ Γ ℱ) ∧
      (∀ 𝒜 : Set (ℕ × ℕ → Bool),
        IsDedekindInfinite 𝒜 → IsIdealMadFamily edIdeal 𝒜 → ¬ Γ 𝒜) ∧
      (∀ 𝒜 : Set (UnderDiag → Bool),
        IsDedekindInfinite 𝒜 → IsIdealMadFamily edFinIdeal 𝒜 → ¬ Γ 𝒜) ∧
      (∀ α < (Cardinal.aleph 1 : Cardinal.{0}).ord,
        ∀ 𝒜 : Set (FinAlphaSpace α → Bool),
          IsDedekindInfinite 𝒜 → IsIdealMadFamily (finAlphaIdeal α) 𝒜 → ¬ Γ 𝒜) :=
  ⟨fun V hV ↦ no_vitaliSet_of_ramsey hΓ hR V hV,
    fun B hB ↦ no_hamelBasis_of_ramsey hΓ hR B hB,
    fun ℱ hℱ ↦ no_maximalIndependentFamily_of_ramsey hΓ hR ℱ hℱ,
    fun 𝒜 hInf hMad ↦ no_dedekindInfinite_edMadFamily_of_ramsey hΓ hR 𝒜 hInf hMad,
    fun 𝒜 hInf hMad ↦ no_dedekindInfinite_edFinMadFamily_of_ramsey hΓ hR 𝒜 hInf hMad,
    fun _ hα 𝒜 hInf hMad ↦ no_dedekindInfinite_finAlphaMad_of_ramsey hΓ hR hα 𝒜 hInf hMad⟩

end Papers.arxiv_2510_17399
