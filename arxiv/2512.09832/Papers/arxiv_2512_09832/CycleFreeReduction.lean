module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09832.CycleFreeBundleOps
public import Papers.arxiv_2512_09832.GraphCoding
public import Papers.arxiv_2512_09832.CotreeBiInterpretation

/-!
# Cycle-Free CBF-Reduction and Theorem 4.12 (`theorem:universalcondition`)

This module completes the cycle-free coding construction from `CycleFreeBase`, `CycleFreeWitness`,
`CycleFreePaths`, `CycleFreeOps`, and `CycleFreeBundleOps`:

- **`cbfReducible_allGraphs_freeClass_of_cycle`**: if a finite graph `G` contains an induced cycle
  `C_k` (`k ≥ 3`), then `AllGraphs` is effectively bi-interpretable (`CBFReducible`) with
  `FreeClass G`.
- **Theorem 4.12 (`universalcondition_tfae`)**: for any finite graph `G`, the following are
  equivalent:
  1. `FreeClass G` is on top for effective bi-interpretability (`OnTopCBF`).
  2. `FreeClass G` is on top for infinitary bi-interpretability (`OnTopBBF`).
  3. `¬ (FreeClass G ⊆ FreeClass (pathGraph 4))`.
-/

public section

open FirstOrder FirstOrder.Language SimpleGraph TauCeti
open TauCeti.RelationalConfiguration
open scoped Pointwise

namespace Papers.arxiv_2512_09832

section CycleFreeReduction

/-! ### 1. Domain permutation, recovery, and canonical isomorphism `lambdaCFFun` -/

/-- For `d = π • cfGraphConfig n hn c`, enumerating `isDesig d` induces a permutation
`τ : Equiv.Perm ℕ` satisfying `π (3 * v) = Nat.nth (isDesig d) (τ v)`. -/
theorem exists_cfDomPerm_of_smul (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (π : Equiv.Perm ℕ) :
    ∃ τ : Equiv.Perm ℕ,
      ∀ v, π (3 * v) = Nat.nth (isDesig (π • cfGraphConfig n hn c)) (τ v) := by
  classical
  let d := π • cfGraphConfig n hn c
  have hinf : {u | isDesig d u}.Infinite := by
    have heq : {u | isDesig d u} = π '' {u | isDesig (cfGraphConfig n hn c) u} := by
      ext u; constructor
      · intro hu; refine ⟨π⁻¹ u, ?_, by simp⟩
        exact (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl (π⁻¹ u)).mpr
          (by simpa [d] using hu)
      · rintro ⟨v, hv, rfl⟩
        exact (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl v).mp hv
    rw [heq]
    exact (infinite_isDesig_cfGraphConfig n hn c).image π.injective.injOn
  let toF : ℕ → ℕ := fun v => Nat.count (isDesig d) (π (3 * v))
  let invF : ℕ → ℕ := fun w => (π⁻¹ (Nat.nth (isDesig d) w)) / 3
  have hdom_pi : ∀ v, isDesig d (π (3 * v)) := fun v =>
    (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl (3 * v)).mp
      (isDesig_cfGraphConfig_dom n hn c v)
  have hmod_inv : ∀ w, (π⁻¹ (Nat.nth (isDesig d) w)) % 3 = 0 := fun w => by
    have hm : isDesig d (Nat.nth (isDesig d) w) := Nat.nth_mem_of_infinite hinf w
    have hm' := (isDesig_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl
      (π⁻¹ (Nat.nth (isDesig d) w))).mpr (by simpa [d] using hm)
    exact (isDesig_cfGraphConfig_iff n hn c _).mp hm'
  refine ⟨⟨toF, invF, fun v => ?_, fun w => ?_⟩, fun v => (Nat.nth_count (hdom_pi v)).symm⟩
  · dsimp only [toF, invF]
    rw [Nat.nth_count (hdom_pi v), Equiv.Perm.inv_def, Equiv.symm_apply_apply]; omega
  · dsimp only [toF, invF]
    have hm := hmod_inv w
    have h3 : 3 * ((π⁻¹ (Nat.nth (isDesig d) w)) / 3) = π⁻¹ (Nat.nth (isDesig d) w) := by omega
    rw [h3, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact Nat.count_nth_of_infinite hinf w

theorem uniqueDomMark_eq_of_domPerm (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (π τ : Equiv.Perm ℕ)
    (hτ : ∀ v, π (3 * v) = Nat.nth (isDesig (π • cfGraphConfig n hn c)) (τ v)) (v : ℕ) :
    uniqueDomMark n (π • cfGraphConfig n hn c) v = (canonDomMarkList n hn (τ⁻¹ v)).map π := by
  let d := π • cfGraphConfig n hn c
  have hnth : Nat.nth (isDesig d) v = π (3 * τ⁻¹ v) := by
    have := hτ (τ⁻¹ v); simpa using this.symm
  have hmw : IsMarkerWitness d n (Nat.nth (isDesig d) v)
      ((canonDomMarkList n hn (τ⁻¹ v)).map π) := by
    rw [hnth]
    exact (isMarkerWitness_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl n (3 * τ⁻¹ v)
      (canonDomMarkList n hn (τ⁻¹ v))).mp (isMarkerWitness_canonDomMark n hn c (τ⁻¹ v))
  refine uniqueDomMark_eq_of_unique hmw fun ws hws => ?_
  have hws' : IsMarkerWitness (cfGraphConfig n hn c) n (3 * τ⁻¹ v) (ws.map (⇑π⁻¹)) := by
    have h1 := (isMarkerWitness_of_perm_smul (c := cfGraphConfig n hn c) (f := π) rfl n
      (3 * τ⁻¹ v) (ws.map (⇑π⁻¹))).mpr
    rw [← hnth] at h1
    exact h1 (by simpa [List.map_map] using hws)
  have heq := isMarkerWitness_dom_unique n hn c (τ⁻¹ v) (ws.map (⇑π⁻¹)) hws'
  have hmap := congrArg (List.map π) heq
  simpa [List.map_map] using hmap

theorem uniquePairBundle_eq_of_domPerm (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (π τ : Equiv.Perm ℕ)
    (hτ : ∀ v, π (3 * v) = Nat.nth (isDesig (π • cfGraphConfig n hn c)) (τ v)) (p : ℕ) :
    uniquePairBundle n (π • cfGraphConfig n hn c) p =
      Nat.pair
        (if symEdge c (τ⁻¹ (pairU p)) (τ⁻¹ (pairV p)) then 1 else 0)
        (Encodable.encode ((canonPairBundleList n hn (τ⁻¹ (pairU p)) (τ⁻¹ (pairV p))).map π)) := by
  let d := π • cfGraphConfig n hn c
  let u₀ := τ⁻¹ (pairU p); let v₀ := τ⁻¹ (pairV p)
  have huv0 : u₀ ≠ v₀ := τ⁻¹.injective.ne (Nat.ne_of_lt (pairU_lt_pairV p))
  have ha : Nat.nth (isDesig d) (pairU p) = π (3 * u₀) := by
    have := hτ u₀; simpa [u₀] using this.symm
  have hb : Nat.nth (isDesig d) (pairV p) = π (3 * v₀) := by
    have := hτ v₀; simpa [v₀] using this.symm
  have hcanon := (isPairBundle_of_perm_smul hn (c := cfGraphConfig n hn c) (f := π) rfl
    (3 * u₀) (3 * v₀) _ _ _ _ _ _).mp (isPairBundle_canon n hn c huv0)
  rw [← ha, ← hb] at hcanon
  refine uniquePairBundle_eq_of_unique ⟨_, _, _, _, _, _, hcanon⟩ fun adj ps m1 m2 m3 m4 hbun => ?_
  have hbun' : IsPairBundle n (cfGraphConfig n hn c) (3 * u₀) (3 * v₀) adj
      (ps.map (⇑π⁻¹)) (m1.map (⇑π⁻¹)) (m2.map (⇑π⁻¹)) (m3.map (⇑π⁻¹)) (m4.map (⇑π⁻¹)) := by
    have h0 := (isPairBundle_of_perm_smul hn (c := cfGraphConfig n hn c) (f := π) rfl
      (3 * u₀) (3 * v₀) adj (ps.map (⇑π⁻¹)) (m1.map (⇑π⁻¹)) (m2.map (⇑π⁻¹))
      (m3.map (⇑π⁻¹)) (m4.map (⇑π⁻¹))).mpr
    rw [← ha, ← hb] at h0
    exact h0 (by simpa [List.map_map] using hbun)
  obtain ⟨hadj, hlist⟩ := isPairBundle_unique n hn c huv0 hbun'
  have hmap := congrArg (List.map π) hlist
  simp only [List.map_append, List.map_map] at hmap
  exact ⟨hadj, by simpa [u₀, v₀] using hmap⟩

private theorem canonPairBundleList_getD_eq (n : ℕ) (hn : 4 ≤ n) {u v : ℕ} (_huv : u ≠ v)
    (j : Fin (cfPairSize n)) :
    (canonPairBundleList n hn u v).getD j.1 0 =
      cfVertexEquiv n hn (.pairGad (pairIdx u v) (if u < v then j else flipLocal n j)) := by
  let p := pairIdx u v
  have hlp : (canonPathList n hn u v).length = n := by simp [canonPathList_eq]
  have hl1 : (canonPairMark1List n hn p).length = n + 1 := by simp [canonPairMark1List_eq]
  have hl2 : (canonPairMark2List n hn p).length = n + 1 := by simp [canonPairMark2List_eq]
  have hl3 : (canonPairMark3List n hn p).length = n + 2 := by simp [canonPairMark3List_eq]
  have hl4 : (canonPairMark4List n hn p).length = n + 2 := by simp [canonPairMark4List_eq]
  have hj : j.1 < 5 * n + 6 := by have := j.2; have := cfPairSize_eq n; omega
  have htot : (canonPairBundleList n hn u v).length = cfPairSize n := by
    rw [canonPairBundleList_eq, cfPairSize_eq]; split_ifs <;> simp [hlp, hl1, hl2, hl3, hl4, p]
    all_goals omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [htot]; exact j.2),
    Option.getD_some]
  simp only [canonPairBundleList_eq]
  by_cases hlt : u < v
  · simp only [hlt, ↓reduceIte]
    by_cases h0 : j.1 < n
    · rw [List.getElem_append_left (by simp [hlp, hl1, hl2, hl3, p]; omega),
        List.getElem_append_left (by simp [hlp, hl1, hl2, p]; omega),
        List.getElem_append_left (by simp [hlp, hl1, p]; omega),
        List.getElem_append_left (by omega)]
      simp [canonPathList_eq, hlt]
    · by_cases h1 : j.1 < 2 * n + 1
      · rw [List.getElem_append_left (by simp [hlp, hl1, hl2, hl3, p]; omega),
          List.getElem_append_left (by simp [hlp, hl1, hl2, p]; omega),
          List.getElem_append_left (by simp [hlp, hl1, p]; omega),
          List.getElem_append_right (by omega)]
        simp only [canonPairMark1List_eq, List.getElem_ofFn, pairMark1Emb_eq, hlp]
        congr 2; apply Fin.ext; dsimp; omega
      · by_cases h2 : j.1 < 3 * n + 2
        · rw [List.getElem_append_left (by simp [hlp, hl1, hl2, hl3, p]; omega),
            List.getElem_append_left (by simp [hlp, hl1, hl2, p]; omega),
            List.getElem_append_right (by simp [hlp, hl1, p]; omega)]
          simp only [canonPairMark2List_eq, List.getElem_ofFn, pairMark2Emb_eq,
            List.length_append, hlp, hl1, p]
          congr 2; apply Fin.ext; dsimp; omega
        · by_cases h3 : j.1 < 4 * n + 4
          · rw [List.getElem_append_left (by simp [hlp, hl1, hl2, hl3, p]; omega),
              List.getElem_append_right (by simp [hlp, hl1, hl2, p]; omega)]
            simp only [canonPairMark3List_eq, List.getElem_ofFn, pairMark3Emb_eq,
              List.length_append, hlp, hl1, hl2, p]
            congr 2; apply Fin.ext; dsimp; omega
          · rw [List.getElem_append_right (by simp [hlp, hl1, hl2, hl3, p]; omega)]
            simp only [canonPairMark4List_eq, List.getElem_ofFn, pairMark4Emb_eq,
              List.length_append, hlp, hl1, hl2, hl3, p]
            congr 2; apply Fin.ext; dsimp; omega
  · simp only [hlt, ↓reduceIte]
    by_cases h0 : j.1 < n
    · rw [List.getElem_append_left (by simp [hlp, hl1, hl2, hl4, p]; omega),
        List.getElem_append_left (by simp [hlp, hl1, hl2, p]; omega),
        List.getElem_append_left (by simp [hlp, hl2, p]; omega),
        List.getElem_append_left (by omega)]
      simp only [canonPathList_eq, List.getElem_ofFn, hlt, ↓reduceIte]
      congr 2; apply Fin.ext; rw [flipLocal_val, flipLocalNat_eq]; simp [h0]
    · by_cases h1 : j.1 < 2 * n + 1
      · rw [List.getElem_append_left (by simp [hlp, hl1, hl2, hl4, p]; omega),
          List.getElem_append_left (by simp [hlp, hl1, hl2, p]; omega),
          List.getElem_append_left (by simp [hlp, hl2, p]; omega),
          List.getElem_append_right (by omega)]
        simp only [canonPairMark2List_eq, List.getElem_ofFn, pairMark2Emb_eq, hlp]
        congr 2; apply Fin.ext; rw [flipLocal_val, flipLocalNat_eq]
        simp only [h0, h1, ↓reduceIte]; omega
      · by_cases h2 : j.1 < 3 * n + 2
        · rw [List.getElem_append_left (by simp [hlp, hl1, hl2, hl4, p]; omega),
            List.getElem_append_left (by simp [hlp, hl1, hl2, p]; omega),
            List.getElem_append_right (by simp [hlp, hl2, p]; omega)]
          simp only [canonPairMark1List_eq, List.getElem_ofFn, pairMark1Emb_eq,
            List.length_append, hlp, hl2, p]
          congr 2; apply Fin.ext; rw [flipLocal_val, flipLocalNat_eq]
          simp only [h0, h1, h2, ↓reduceIte]; omega
        · by_cases h3 : j.1 < 4 * n + 4
          · rw [List.getElem_append_left (by simp [hlp, hl1, hl2, hl4, p]; omega),
              List.getElem_append_right (by simp [hlp, hl1, hl2, p]; omega)]
            simp only [canonPairMark4List_eq, List.getElem_ofFn, pairMark4Emb_eq,
              List.length_append, hlp, hl1, hl2, p]
            congr 2; apply Fin.ext; rw [flipLocal_val, flipLocalNat_eq]
            simp only [h0, h1, h2, h3, ↓reduceIte]; omega
          · rw [List.getElem_append_right (by simp [hlp, hl1, hl2, hl4, p]; omega)]
            simp only [canonPairMark3List_eq, List.getElem_ofFn, pairMark3Emb_eq,
              List.length_append, hlp, hl1, hl2, hl4, p]
            congr 2; apply Fin.ext; rw [flipLocal_val, flipLocalNat_eq]
            simp only [h0, h1, h2, h3, ↓reduceIte]; omega

/-- Recovered atomic diagram of the original graph from a cycle-free coded graph `d`. -/
noncomputable def recoverCFDiag (n : ℕ) (d : RelationalConfiguration Language.graph ℕ)
    (k : ℕ) : ℕ :=
  if k.unpair.1 = graphAdjRelCode then
    match Denumerable.ofNat (List ℕ) k.unpair.2 with
    | [u, v] =>
      if u ≠ v ∧ (uniquePairBundle n d (pairIdx u v)).unpair.1 ≠ 0 then 1 else 0
    | _ => 0
  else 0

theorem recoverCFDiag_smul_eq (n : ℕ) (hn : 4 ≤ n)
    {c : RelationalConfiguration Language.graph ℕ} (hc : IsSimpleGraph c)
    (π τ : Equiv.Perm ℕ)
    (hτ : ∀ v, π (3 * v) = Nat.nth (isDesig (π • cfGraphConfig n hn c)) (τ v)) :
    recoverCFDiag n (π • cfGraphConfig n hn c) = atomicDiag (τ • c) := by
  funext k
  rw [atomicDiag_graph_eq]
  dsimp only [recoverCFDiag]
  by_cases hk : k.unpair.1 = graphAdjRelCode
  · simp only [hk, ↓reduceIte]
    cases Denumerable.ofNat (List ℕ) k.unpair.2 with
    | nil => rfl
    | cons u t =>
      cases t with
      | nil => rfl
      | cons v t' =>
        cases t' with
        | nil =>
          dsimp only
          have hsg : IsSimpleGraph (τ • c) := hc.restrict (⇑τ⁻¹)
          rw [eval_atom_adj_eq_adjAtom_of_isSimpleGraph hsg]
          by_cases huv : u = v
          · subst huv
            have hloop := (isSimpleGraph_iff.mp hsg).2 u
            simp [hloop]
          · rw [uniquePairBundle_eq_of_domPerm n hn c π τ hτ (pairIdx u v), Nat.unpair_pair]
            have hsym : symEdge c (τ⁻¹ (pairU (pairIdx u v))) (τ⁻¹ (pairV (pairIdx u v))) =
                (τ • c).eval (adjAtom u v) := by
              rw [pairU_pairIdx huv, pairV_pairIdx huv]
              rcases le_total u v with hle | hle
              · rw [min_eq_left hle, max_eq_right hle, symEdge_eq_eval hc,
                  eval_perm_smul_adjAtom]; rfl
              · rw [min_eq_right hle, max_eq_left hle, symEdge_comm, symEdge_eq_eval hc,
                  eval_perm_smul_adjAtom]; rfl
            rw [hsym]
            cases (τ • c).eval (adjAtom u v) <;> simp [huv]
        | cons w t'' => rfl
  · simp only [hk, ↓reduceIte]

/-- Canonical recovery bijection `lambdaCFFun n hn d : ℕ → ℕ` mapping `cfGraphConfig n hn (Gobj d)`
onto `d`. -/
noncomputable def lambdaCFFun (n : ℕ) (_hn : 4 ≤ n)
    (d : RelationalConfiguration Language.graph ℕ) (u : ℕ) : ℕ :=
  if u % 3 = 0 then Nat.nth (isDesig d) (u / 3)
  else if u % 3 = 1 then (uniqueDomMark n d ((u / 3) / n)).getD ((u / 3) % n) 0
  else (Denumerable.ofNat (List ℕ)
    (uniquePairBundle n d ((u / 3) / cfPairSize n)).unpair.2).getD ((u / 3) % cfPairSize n) 0

theorem lambdaCFFun_eq_mul (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (π τ : Equiv.Perm ℕ)
    (hτ : ∀ v, π (3 * v) = Nat.nth (isDesig (π • cfGraphConfig n hn c)) (τ v)) :
    lambdaCFFun n hn (π • cfGraphConfig n hn c) = ⇑(π * mapCFPerm n hn τ⁻¹) := by
  let d := π • cfGraphConfig n hn c
  funext u
  dsimp only [lambdaCFFun]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, mapCFPerm_apply]
  by_cases h0 : u % 3 = 0
  · simp only [h0, ↓reduceIte]
    have hcu : (cfVertexEquiv n hn).symm u = .dom (u / 3) := by
      have : u = 3 * (u / 3) := by omega
      conv_lhs => rw [this]
      exact cfVertexEquiv_symm_mul3 n hn (u / 3)
    rw [hcu, mapCFVertex_dom, cfVertexEquiv_dom]
    have := hτ (τ⁻¹ (u / 3)); simpa using this.symm
  · by_cases h1 : u % 3 = 1
    · simp only [h1, ↓reduceIte]
      have hcu : (cfVertexEquiv n hn).symm u =
          .domMark ((u / 3) / n) ⟨(u / 3) % n, Nat.mod_lt _ (by omega)⟩ := by
        rw [cfVertexEquiv_symm_eq]; simp [h1]
      rw [hcu, mapCFVertex_domMark]
      rw [uniqueDomMark_eq_of_domPerm n hn c π τ hτ ((u / 3) / n)]
      have hlt : (u / 3) % n < n := Nat.mod_lt _ (by omega)
      simp [canonDomMarkList_eq, List.getD_eq_getElem?_getD, hlt]
    · simp only [h0, h1, ↓reduceIte]
      have hpos : 0 < cfPairSize n := by rw [cfPairSize_eq]; omega
      let p := (u / 3) / cfPairSize n
      let j : Fin (cfPairSize n) := ⟨(u / 3) % cfPairSize n, Nat.mod_lt _ hpos⟩
      have hcu : (cfVertexEquiv n hn).symm u = .pairGad p j := by
        rw [cfVertexEquiv_symm_eq]; simp [h0, h1, p, j]
      rw [hcu, mapCFVertex_pairGad]
      rw [uniquePairBundle_eq_of_domPerm n hn c π τ hτ p, Nat.unpair_pair,
        Denumerable.ofNat_encode]
      have huv0 : τ⁻¹ (pairU p) ≠ τ⁻¹ (pairV p) :=
        τ⁻¹.injective.ne (Nat.ne_of_lt (pairU_lt_pairV p))
      have hlen : (canonPairBundleList n hn (τ⁻¹ (pairU p)) (τ⁻¹ (pairV p))).length =
          cfPairSize n := by
        rw [canonPairBundleList_eq, cfPairSize_eq]
        split_ifs <;> simp [canonPathList_eq, canonPairMark1List_eq, canonPairMark2List_eq,
          canonPairMark3List_eq, canonPairMark4List_eq] <;> omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [hlen]; exact j.2), Option.map_some, Option.getD_some]
      have hget := canonPairBundleList_getD_eq n hn huv0 j
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact j.2),
        Option.getD_some] at hget
      rw [hget]

/-! ### 2. Effective bi-interpretability `AllGraphs ≤_CBF FreeClass G` when `C_k ↪g G` -/

/-- `cfGraphConfig n hn c` contains no simple cycle of length `3 ≤ k < n`. -/
theorem cfGraph_no_short_cycle (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k < n)
    (w : Fin k → CFVertex n) (hinj : Function.Injective w)
    (hstep : ∀ i : Fin k,
      cfVertexAdj n c (w i) (w ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) = true) :
    False := by
  have h := cfGraph_cycle_in_marker n hn c hk3 (by omega) w hinj hstep
  rcases h with ⟨_, hk, _⟩ | ⟨_, hk, _⟩ | ⟨_, hk, _⟩ | ⟨_, hk, _⟩ | ⟨_, hk, _⟩ <;> omega

/-- If a finite graph `G` contains an induced cycle `C_k` (`k ≥ 3`) with `k < n`, then
`cfGraphConfig n hn c ∈ FreeClass G`. -/
theorem cfGraph_mem_freeClass_of_cycle {m : ℕ} {G : SimpleGraph (Fin m)}
    {k : ℕ} (hk3 : 3 ≤ k) (hC : Nonempty (cycleGraph k ↪g G))
    (n : ℕ) (hn : 4 ≤ n) (hkn : k < n)
    (c : RelationalConfiguration Language.graph ℕ) :
    cfGraphConfig n hn c ∈ FreeClass G := by
  rw [mem_freeClass_iff]
  refine ⟨cfGraphConfig_mem_allGraphs n hn c, ⟨fun eG => ?_⟩⟩
  obtain ⟨eC⟩ := hC
  let e : cycleGraph k ↪g
      (cfGraphConfig n hn c).toSimpleGraph (cfGraphConfig_mem_allGraphs n hn c) :=
    eC.trans eG
  let w : Fin k → CFVertex n := fun i => (cfVertexEquiv n hn).symm (e i)
  have hinj : Function.Injective w := (cfVertexEquiv n hn).symm.injective.comp e.injective
  have hstep : ∀ i : Fin k,
      cfVertexAdj n c (w i) (w ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) = true := by
    intro i
    have hadjC : (cycleGraph k).Adj i ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      rw [SimpleGraph.cycleGraph_adj']; right; simp only [Fin.val_sub]
      by_cases hi : i.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hi, show k - i.1 + (i.1 + 1) = k + 1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · rw [show i.1 + 1 = k by omega, Nat.mod_self, Nat.add_zero,
          show k - i.1 = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hadjG := (toSimpleGraph_adj _ _ _ _).mp (e.map_rel_iff.mpr hadjC)
    simpa [w, eval_adjAtom_cfGraphConfig] using hadjG
  exact cfGraph_no_short_cycle n hn c hk3 hkn w hinj hstep

/-- If a finite graph `G` contains an induced cycle `C_k` (`k ≥ 3`), then `AllGraphs` is
effectively bi-interpretable (`CBFReducible`) with `FreeClass G`. -/
theorem cbfReducible_allGraphs_freeClass_of_cycle {m k : ℕ} {G : SimpleGraph (Fin m)}
    (hk3 : 3 ≤ k) (hC : Nonempty (cycleGraph k ↪g G)) :
    CBFReducible AllGraphs (FreeClass G) := by
  classical
  let n : ℕ := k + 1
  have hn : 4 ≤ n := by omega
  have hkn : k < n := by omega
  -- Forward computable functor `F : AllGraphs → FreeClass G`
  let F : ComputableFunctor AllGraphs (FreeClass G) :=
    { obj := cfGraphConfig n hn
      map := fun _ _ f => mapCFPerm n hn f
      obj_mem := fun c _ => cfGraph_mem_freeClass_of_cycle hk3 hC n hn hkn c
      map_iso := fun _ _ _ _ _ hf => mapCFPerm_smul_cfGraphConfig n hn hf
      map_id := fun _ _ => mapCFPerm_one n hn
      map_comp := fun _ _ _ _ _ _ f g _ _ => mapCFPerm_mul n hn g f
      obj_computable := ⟨fun O => atomicDiag (cfGraphConfig n hn (ofAtomicDiag O)),
        isTuringOpOn_atomicDiag_cfGraphConfig n hn,
        fun c _ => by dsimp only; rw [ofAtomicDiag_atomicDiag]⟩
      map_computable := by
        obtain ⟨Φs, hΦs, hΦseq⟩ := isTuringOp_mapCFPerm n hn
        exact ⟨Φs, hΦs.toOn, fun c _ d _ f _ => hΦseq c d f⟩ }
  have hcl_sub : atomicDiag '' (isoClosure (F.obj '' AllGraphs)) ⊆ cfIsoDiagSet n hn :=
    Set.Subset.rfl
  -- Domain-induced permutation from `h : d₁ ≅ d₂`
  let domPermFun (d₁ d₂ : RelationalConfiguration Language.graph ℕ) (h : Equiv.Perm ℕ) :
      ℕ → ℕ :=
    fun v => Nat.count (isDesig d₂) (h (Nat.nth (isDesig d₁) v))
  have hdomPerm_bij : ∀ d₁ ∈ isoClosure (F.obj '' AllGraphs),
      ∀ d₂ ∈ isoClosure (F.obj '' AllGraphs), ∀ h : Equiv.Perm ℕ, h • d₁ = d₂ →
      Function.LeftInverse (domPermFun d₂ d₁ h⁻¹) (domPermFun d₁ d₂ h) ∧
      Function.RightInverse (domPermFun d₂ d₁ h⁻¹) (domPermFun d₁ d₂ h) := by
    intro d₁ hd₁ d₂ hd₂ h hh
    have hinf₁ : {u | isDesig d₁ u}.Infinite := by
      simpa [ofAtomicDiag_atomicDiag] using
        infinite_isDesig_of_mem_cfIsoDiagSet (hcl_sub ⟨d₁, hd₁, rfl⟩)
    have hinf₂ : {u | isDesig d₂ u}.Infinite := by
      simpa [ofAtomicDiag_atomicDiag] using
        infinite_isDesig_of_mem_cfIsoDiagSet (hcl_sub ⟨d₂, hd₂, rfl⟩)
    have hinv_h : h⁻¹ • d₂ = d₁ := inv_smul_eq_iff.mpr hh.symm
    constructor
    · intro v; dsimp only [domPermFun]
      have hm : isDesig d₂ (h (Nat.nth (isDesig d₁) v)) :=
        (isDesig_of_perm_smul hh _).mp (Nat.nth_mem_of_infinite hinf₁ v)
      rw [Nat.nth_count hm, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact Nat.count_nth_of_infinite hinf₁ v
    · intro v; dsimp only [domPermFun]
      have hm : isDesig d₁ (h⁻¹ (Nat.nth (isDesig d₂) v)) :=
        (isDesig_of_perm_smul hinv_h _).mp (Nat.nth_mem_of_infinite hinf₂ v)
      rw [Nat.nth_count hm, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact Nat.count_nth_of_infinite hinf₂ v
  let domPerm (d₁ d₂ : RelationalConfiguration Language.graph ℕ) (h : Equiv.Perm ℕ) :
      Equiv.Perm ℕ :=
    if hp : d₁ ∈ isoClosure (F.obj '' AllGraphs) ∧
        d₂ ∈ isoClosure (F.obj '' AllGraphs) ∧ h • d₁ = d₂ then
      ⟨domPermFun d₁ d₂ h, domPermFun d₂ d₁ h⁻¹,
        (hdomPerm_bij d₁ hp.1 d₂ hp.2.1 h hp.2.2).1,
        (hdomPerm_bij d₁ hp.1 d₂ hp.2.1 h hp.2.2).2⟩
    else 1
  -- Inverse object map `Gobj`
  let Gobj (d : RelationalConfiguration Language.graph ℕ) :
      RelationalConfiguration Language.graph ℕ :=
    ofAtomicDiag (recoverCFDiag n d)
  have hGobj_smul : ∀ {c : RelationalConfiguration Language.graph ℕ}, IsSimpleGraph c →
      ∀ (π τ : Equiv.Perm ℕ),
      (∀ v, π (3 * v) = Nat.nth (isDesig (π • F.obj c)) (τ v)) →
      Gobj (π • F.obj c) = τ • c ∧
      atomicDiag (Gobj (π • F.obj c)) = recoverCFDiag n (π • F.obj c) := by
    intro c hc π τ hτ
    have hrec := recoverCFDiag_smul_eq n hn hc π τ hτ
    have hg : Gobj (π • F.obj c) = τ • c := by
      dsimp only [Gobj, F]; rw [hrec, ofAtomicDiag_atomicDiag]
    exact ⟨hg, by rw [hg, hrec]⟩
  have hGobj_F : ∀ c ∈ AllGraphs, Gobj (F.obj c) = c := fun c hc => by
    have h := (hGobj_smul hc 1 1 (fun v => by
      rw [one_smul]; exact (nth_isDesig_cfGraphConfig n hn c v).symm)).1
    simpa using h
  have hGobj_mem : ∀ d ∈ isoClosure (F.obj '' AllGraphs), Gobj d ∈ AllGraphs := by
    rintro d ⟨_, ⟨c, hc, rfl⟩, hcd⟩
    obtain ⟨π, hπ⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
    obtain ⟨τ, hτ⟩ := exists_cfDomPerm_of_smul n hn c π
    rw [← hπ, (hGobj_smul hc π τ hτ).1]
    exact hc.restrict (⇑τ⁻¹)
  have hG_map_iso : ∀ d₁ ∈ isoClosure (F.obj '' AllGraphs),
      ∀ d₂ ∈ isoClosure (F.obj '' AllGraphs),
      ∀ h : Equiv.Perm ℕ, h • d₁ = d₂ → domPerm d₁ d₂ h • Gobj d₁ = Gobj d₂ := by
    intro d₁ hd₁ d₂ hd₂ h hh
    have ⟨_, ⟨c₁, hc₁, rfl⟩, hcd₁⟩ := hd₁
    obtain ⟨π₁, hπ₁⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd₁
    obtain ⟨τ₁, hτ₁⟩ := exists_cfDomPerm_of_smul n hn c₁ π₁
    have hπ₂ : (h * π₁) • F.obj c₁ = d₂ := by rw [mul_smul, hπ₁, hh]
    have hinf₁ : {u | isDesig d₁ u}.Infinite := by
      simpa [ofAtomicDiag_atomicDiag] using
        infinite_isDesig_of_mem_cfIsoDiagSet (hcl_sub ⟨d₁, hd₁, rfl⟩)
    have hτ₂ : ∀ v, (h * π₁) (3 * v) =
        Nat.nth (isDesig ((h * π₁) • F.obj c₁)) ((domPerm d₁ d₂ h * τ₁) v) := by
      intro v; rw [hπ₂]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, domPerm, hd₁, hd₂, hh, and_self,
        ↓reduceDIte, Equiv.coe_fn_mk, domPermFun]
      have h1 : π₁ (3 * v) = Nat.nth (isDesig d₁) (τ₁ v) := by rw [← hπ₁]; exact hτ₁ v
      rw [h1]
      have hm : isDesig d₂ (h (Nat.nth (isDesig d₁) (τ₁ v))) :=
        (isDesig_of_perm_smul hh _).mp (Nat.nth_mem_of_infinite hinf₁ (τ₁ v))
      exact (Nat.nth_count hm).symm
    have hg1 : Gobj d₁ = τ₁ • c₁ := by rw [← hπ₁]; exact (hGobj_smul hc₁ π₁ τ₁ hτ₁).1
    have hg2 : Gobj d₂ = (domPerm d₁ d₂ h * τ₁) • c₁ := by
      conv_lhs => rw [← hπ₂]
      exact (hGobj_smul hc₁ (h * π₁) (domPerm d₁ d₂ h * τ₁) hτ₂).1
    rw [hg1, hg2, mul_smul]
  -- Inverse computable functor `G : isoClosure (F.obj '' AllGraphs) → AllGraphs`
  let G : ComputableFunctor (isoClosure (F.obj '' AllGraphs)) AllGraphs :=
    { obj := Gobj
      map := domPerm
      obj_mem := hGobj_mem
      map_iso := hG_map_iso
      map_id := fun d hd => by
        have hinf : {u | isDesig d u}.Infinite := by
          simpa [ofAtomicDiag_atomicDiag] using
            infinite_isDesig_of_mem_cfIsoDiagSet (hcl_sub ⟨d, hd, rfl⟩)
        ext v
        simp only [domPerm, hd, one_smul, and_self, ↓reduceDIte, Equiv.coe_fn_mk, domPermFun,
          Equiv.Perm.coe_one, id_eq]
        exact Nat.count_nth_of_infinite hinf v
      map_comp := fun d₁ hd₁ d₂ hd₂ d₃ hd₃ h₁ h₂ hh₁ hh₂ => by
        have hinf₁ : {u | isDesig d₁ u}.Infinite := by
          simpa [ofAtomicDiag_atomicDiag] using
            infinite_isDesig_of_mem_cfIsoDiagSet (hcl_sub ⟨d₁, hd₁, rfl⟩)
        have h12 : (h₂ * h₁) • d₁ = d₃ := by rw [mul_smul, hh₁, hh₂]
        ext v
        simp only [domPerm, hd₁, hd₂, hd₃, hh₁, hh₂, h12, and_self, ↓reduceDIte,
          Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk, domPermFun]
        have hm : isDesig d₂ (h₁ (Nat.nth (isDesig d₁) v)) :=
          (isDesig_of_perm_smul hh₁ _).mp (Nat.nth_mem_of_infinite hinf₁ v)
        rw [Nat.nth_count hm]
      obj_computable := by
        let S := atomicDiag '' (isoClosure (F.obj '' AllGraphs))
        let pairOfAtom : ℕ → ℕ := fun k =>
          let l := Denumerable.ofNat (List ℕ) k.unpair.2
          pairIdx (l.getD 0 0) (l.getD 1 0)
        have hpoa : Primrec pairOfAtom :=
          primrec_pairIdx.comp (Primrec.pair
            (primrec_getD.comp (Primrec.pair
              ((Primrec.ofNat (List ℕ)).comp primrec_unpairR) (.const 0)))
            (primrec_getD.comp (Primrec.pair
              ((Primrec.ofNat (List ℕ)).comp primrec_unpairR) (.const 1))))
        have hbun : IsTuringOpOn S (fun O k =>
            uniquePairBundle n (ofAtomicDiag (L := Language.graph) O) (pairOfAtom k)) :=
          (isTuringOpOn_uniquePairBundle n hn).precomp_computable hpoa.to_comp
        have hid : IsTuringOpOn S (fun _ k => k) :=
          (IsTuringOp.const_of_computable Computable.id).toOn
        let post : ℕ → ℕ := fun q =>
          let k := q.unpair.1; let b := q.unpair.2
          let l := Denumerable.ofNat (List ℕ) k.unpair.2
          if k.unpair.1 = graphAdjRelCode ∧ l.length = 2 ∧
              l.getD 0 0 ≠ l.getD 1 0 ∧ b.unpair.1 ≠ 0 then 1 else 0
        have hpost : Computable post := by
          let pk := primrec_unpairL; let pb := primrec_unpairR
          let pl := (Primrec.ofNat (List ℕ)).comp (primrec_unpairR.comp pk)
          have h1 := Primrec.eq.comp (primrec_unpairL.comp pk) (.const graphAdjRelCode)
          have h2 := Primrec.eq.comp (Primrec.list_length.comp pl) (.const 2)
          have h3 := PrimrecPred.not (Primrec.eq.comp
            (primrec_getD.comp (Primrec.pair pl (.const 0)))
            (primrec_getD.comp (Primrec.pair pl (.const 1))))
          have h4 := PrimrecPred.not (Primrec.eq.comp (primrec_unpairL.comp pb) (.const 0))
          exact ((Primrec.ite (PrimrecPred.and h1 (PrimrecPred.and h2 (PrimrecPred.and h3 h4)))
            (.const 1) (.const 0)).of_eq fun _ => rfl).to_comp
        refine ⟨_, (hid.pair hbun).postcomp_computable hpost, fun d hd => funext fun k => ?_⟩
        obtain ⟨_, ⟨c, hc, rfl⟩, hcd⟩ := hd
        obtain ⟨π, hπ⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
        obtain ⟨τ, hτ⟩ := exists_cfDomPerm_of_smul n hn c π
        have hrec_eq : atomicDiag (Gobj d) = recoverCFDiag n d := by
          rw [← hπ]; exact (hGobj_smul hc π τ hτ).2
        rw [hrec_eq]
        dsimp only [post, pairOfAtom, recoverCFDiag]
        simp only [Nat.unpair_pair, ofAtomicDiag_atomicDiag]
        by_cases hk : k.unpair.1 = graphAdjRelCode
        · rcases hl : Denumerable.ofNat (List ℕ) k.unpair.2 with _ | ⟨u, _ | ⟨v, _ | ⟨w, t⟩⟩⟩
          · simp [hk]
          · simp [hk]
          · simp [hk]
          · simp [hk]
        · simp [hk]
      map_computable := by
        let Siso := isoOracleSet (isoClosure (F.obj '' AllGraphs))
        have hnth1 : IsTuringOpOn Siso (fun O v =>
            Nat.nth (isDesig (ofAtomicDiag (L := Language.graph) (fun m => O (2 * m)))) v) :=
          (isTuringOpOn_cfDomNth n hn).comp IsTuringOp.proj1_join3.toOn (by
            rintro _ ⟨d₁, hd₁, _, _, _, _, rfl⟩
            exact ⟨d₁, hd₁, funext fun m => (join3_proj1 _ _ _ m).symm⟩)
        have hcnt2 : IsTuringOpOn Siso (fun O u =>
            Nat.count (isDesig (ofAtomicDiag (L := Language.graph)
              (fun m => O (2 * (2 * m + 1) + 1)))) u) :=
          (isTuringOpOn_cfDomCount n hn).comp IsTuringOp.proj3_join3.toOn (by
            rintro _ ⟨_, _, d₂, hd₂, _, _, rfl⟩
            exact ⟨d₂, hd₂, funext fun m => (join3_proj3 _ _ _ m).symm⟩)
        refine ⟨_, hcnt2.eval_comp (IsTuringOp.proj2_join3.toOn.eval_comp hnth1),
          fun d₁ hd₁ d₂ hd₂ h hh => funext fun v => ?_⟩
        have he1 : (fun m => join3 (atomicDiag d₁) (⇑h) (atomicDiag d₂) (2 * m)) =
            atomicDiag d₁ := funext fun m => join3_proj1 _ _ _ m
        have he3 : (fun m => join3 (atomicDiag d₁) (⇑h) (atomicDiag d₂) (2 * (2 * m + 1) + 1)) =
            atomicDiag d₂ := funext fun m => join3_proj3 _ _ _ m
        rw [he1, he3]
        simp only [join3_proj2, ofAtomicDiag_atomicDiag, domPerm, hd₁, hd₂, hh,
          and_self, ↓reduceDIte, Equiv.coe_fn_mk, domPermFun] }
  -- Effective natural isomorphism `ΛC : G ∘ F ≅ Id` (identity permutation)
  have hGF_map : ∀ c₁ ∈ AllGraphs, ∀ c₂ ∈ AllGraphs, ∀ f : Equiv.Perm ℕ, f • c₁ = c₂ →
      G.map (F.obj c₁) (F.obj c₂) (F.map c₁ c₂ f) = f := by
    intro c₁ hc₁ c₂ hc₂ f hf
    have hFc₁ : F.obj c₁ ∈ isoClosure (F.obj '' AllGraphs) :=
      subset_isoClosure _ ⟨c₁, hc₁, rfl⟩
    have hFc₂ : F.obj c₂ ∈ isoClosure (F.obj '' AllGraphs) :=
      subset_isoClosure _ ⟨c₂, hc₂, rfl⟩
    have hmf : F.map c₁ c₂ f • F.obj c₁ = F.obj c₂ := F.map_iso c₁ hc₁ c₂ hc₂ f hf
    ext v
    simp only [G, domPerm, hFc₁, hFc₂, hmf, and_self, ↓reduceDIte, Equiv.coe_fn_mk, domPermFun, F]
    rw [nth_isDesig_cfGraphConfig]
    have hm3 : mapCFPerm n hn f (3 * v) = 3 * f v := by
      rw [mapCFPerm_apply, cfVertexEquiv_symm_mul3]; rfl
    rw [hm3]
    exact count_isDesig_cfGraphConfig n hn c₂ (f v)
  let ΛC : EffectiveIso (G.comp F.toIsoClosure) (ComputableFunctor.id AllGraphs) :=
    { iso := fun _ => 1
      iso_mem := fun c hc => by
        change (1 : Equiv.Perm ℕ) • Gobj (F.obj c) = c
        rw [one_smul, hGobj_F c hc]
      naturality := fun c₁ hc₁ c₂ hc₂ f hf => by
        change (1 : Equiv.Perm ℕ) * G.map (F.obj c₁) (F.obj c₂) (F.map c₁ c₂ f) = f * 1
        rw [one_mul, mul_one, hGF_map c₁ hc₁ c₂ hc₂ f hf]
      iso_computable := ⟨fun _ m => m, (IsTuringOp.const_of_computable Computable.id).toOn,
        fun _ _ => rfl⟩ }
  -- Effective natural isomorphism `ΛD : F ∘ G ≅ Id` via `lambdaCFFun`
  have hlamD_bij : ∀ d ∈ isoClosure (F.obj '' AllGraphs),
      Function.Bijective (lambdaCFFun n hn d) := by
    rintro d ⟨_, ⟨c, _, rfl⟩, hcd⟩
    obtain ⟨π, hπ⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
    obtain ⟨τ, hτ⟩ := exists_cfDomPerm_of_smul n hn c π
    rw [← hπ, lambdaCFFun_eq_mul n hn c π τ hτ]
    exact (π * mapCFPerm n hn τ⁻¹).bijective
  let lamDperm (d : RelationalConfiguration Language.graph ℕ) : Equiv.Perm ℕ :=
    if h : d ∈ isoClosure (F.obj '' AllGraphs) then
      Equiv.ofBijective (lambdaCFFun n hn d) (hlamD_bij d h)
    else 1
  have hlamD_eq : ∀ d ∈ isoClosure (F.obj '' AllGraphs),
      (lamDperm d : ℕ → ℕ) = lambdaCFFun n hn d := fun d hd => by simp [lamDperm, hd]
  have hlamD_smul_eq : ∀ (c : RelationalConfiguration Language.graph ℕ) (π τ : Equiv.Perm ℕ),
      π • F.obj c ∈ isoClosure (F.obj '' AllGraphs) →
      (∀ v, π (3 * v) = Nat.nth (isDesig (π • F.obj c)) (τ v)) →
      lamDperm (π • F.obj c) = π * mapCFPerm n hn τ⁻¹ := by
    intro c π τ hmem hτ
    ext u; rw [hlamD_eq _ hmem]
    exact congrFun (lambdaCFFun_eq_mul n hn c π τ hτ) u
  let ΛD : EffectiveIso (F.toIsoClosure.comp G)
      (ComputableFunctor.id (isoClosure (F.obj '' AllGraphs))) :=
    { iso := lamDperm
      iso_mem := fun d hd => by
        rcases hd with ⟨_, ⟨c, hc, rfl⟩, hcd⟩
        obtain ⟨π, hπ⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
        obtain ⟨τ, hτ⟩ := exists_cfDomPerm_of_smul n hn c π
        have hmem : π • F.obj c ∈ isoClosure (F.obj '' AllGraphs) := by
          rw [hπ]; exact ⟨_, ⟨c, hc, rfl⟩, hcd⟩
        change lamDperm d • F.obj (Gobj d) = d
        rw [← hπ, hlamD_smul_eq c π τ hmem hτ, (hGobj_smul hc π τ hτ).1, mul_smul]
        have hstep : mapCFPerm n hn τ⁻¹ • F.obj (τ • c) = F.obj c :=
          mapCFPerm_smul_cfGraphConfig n hn (inv_smul_smul τ c)
        rw [hstep]
      naturality := fun d₁ hd₁ d₂ hd₂ h hh => by
        have ⟨_, ⟨c₁, hc₁, rfl⟩, hcd₁⟩ := hd₁
        obtain ⟨π₁, hπ₁⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd₁
        obtain ⟨τ₁, hτ₁⟩ := exists_cfDomPerm_of_smul n hn c₁ π₁
        have hπ₂ : (h * π₁) • F.obj c₁ = d₂ := by rw [mul_smul, hπ₁, hh]
        have hinf₁ : {u | isDesig d₁ u}.Infinite := by
          simpa [ofAtomicDiag_atomicDiag] using
            infinite_isDesig_of_mem_cfIsoDiagSet (hcl_sub ⟨d₁, hd₁, rfl⟩)
        have hτ₂ : ∀ v, (h * π₁) (3 * v) =
            Nat.nth (isDesig ((h * π₁) • F.obj c₁)) ((domPerm d₁ d₂ h * τ₁) v) := by
          intro v; rw [hπ₂]
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, domPerm, hd₁, hd₂, hh, and_self,
            ↓reduceDIte, Equiv.coe_fn_mk, domPermFun]
          have h1 : π₁ (3 * v) = Nat.nth (isDesig d₁) (τ₁ v) := by rw [← hπ₁]; exact hτ₁ v
          rw [h1]
          have hm : isDesig d₂ (h (Nat.nth (isDesig d₁) (τ₁ v))) :=
            (isDesig_of_perm_smul hh _).mp (Nat.nth_mem_of_infinite hinf₁ (τ₁ v))
          exact (Nat.nth_count hm).symm
        change lamDperm d₂ * mapCFPerm n hn (domPerm d₁ d₂ h) = h * lamDperm d₁
        have h1 := hlamD_smul_eq c₁ π₁ τ₁ (by rw [hπ₁]; exact hd₁) hτ₁
        have h2 := hlamD_smul_eq c₁ (h * π₁) (domPerm d₁ d₂ h * τ₁) (by rw [hπ₂]; exact hd₂) hτ₂
        rw [hπ₁] at h1; rw [hπ₂] at h2
        rw [h1, h2, mul_assoc, ← mapCFPerm_mul, mul_inv_rev, mul_assoc (τ₁⁻¹),
          inv_mul_cancel, mul_one, mul_assoc]
      iso_computable := by
        let S := atomicDiag '' (isoClosure (F.obj '' AllGraphs))
        have h0 : IsTuringOpOn S (fun O u =>
            Nat.nth (isDesig (ofAtomicDiag (L := Language.graph) O)) (u / 3)) :=
          (isTuringOpOn_cfDomNth n hn).precomp_computable
            (Primrec.nat_div.comp Primrec.id (.const 3)).to_comp
        have h1 : IsTuringOpOn S (fun O u =>
            Encodable.encode (uniqueDomMark n (ofAtomicDiag (L := Language.graph) O)
              ((u / 3) / n))) :=
          (isTuringOpOn_uniqueDomMark n hn).precomp_computable
            (Primrec.nat_div.comp (Primrec.nat_div.comp Primrec.id (.const 3)) (.const n)).to_comp
        have h2 : IsTuringOpOn S (fun O u =>
            uniquePairBundle n (ofAtomicDiag (L := Language.graph) O)
              ((u / 3) / cfPairSize n)) :=
          (isTuringOpOn_uniquePairBundle n hn).precomp_computable
            (Primrec.nat_div.comp (Primrec.nat_div.comp Primrec.id (.const 3))
              (.const (cfPairSize n))).to_comp
        have hid : IsTuringOpOn S (fun _ u => u) :=
          (IsTuringOp.const_of_computable Computable.id).toOn
        let post : ℕ → ℕ := fun q =>
          let u := q.unpair.1
          let r := q.unpair.2
          if u % 3 = 0 then r.unpair.1
          else if u % 3 = 1 then
            (Denumerable.ofNat (List ℕ) r.unpair.2.unpair.1).getD ((u / 3) % n) 0
          else
            (Denumerable.ofNat (List ℕ) r.unpair.2.unpair.2.unpair.2).getD
              ((u / 3) % cfPairSize n) 0
        have hpost : Computable post := by
          let pu := primrec_unpairL; let pr := primrec_unpairR
          let pu3 := Primrec.nat_div.comp pu (.const 3)
          let hr0 := Primrec.eq.comp (Primrec.nat_mod.comp pu (.const 3)) (.const 0)
          let hr1 := Primrec.eq.comp (Primrec.nat_mod.comp pu (.const 3)) (.const 1)
          let hv0 := primrec_unpairL.comp pr
          let hv1 := primrec_getD.comp (Primrec.pair
            ((Primrec.ofNat (List ℕ)).comp (primrec_unpairL.comp (primrec_unpairR.comp pr)))
            (Primrec.nat_mod.comp pu3 (.const n)))
          let hv2 := primrec_getD.comp (Primrec.pair
            ((Primrec.ofNat (List ℕ)).comp
              (primrec_unpairR.comp (primrec_unpairR.comp (primrec_unpairR.comp pr))))
            (Primrec.nat_mod.comp pu3 (.const (cfPairSize n))))
          exact (Primrec.ite hr0 hv0 (Primrec.ite hr1 hv1 hv2)).to_comp
        refine ⟨_, (hid.pair (h0.pair (h1.pair h2))).postcomp_computable hpost,
          fun d hd => funext fun u => ?_⟩
        rw [hlamD_eq d hd]
        simp only [post, Nat.unpair_pair, ofAtomicDiag_atomicDiag, Denumerable.ofNat_encode,
          lambdaCFFun] }
  refine ⟨F, G, ΛC, ΛD, fun c hc => ?_, fun d hd => ?_⟩
  · have hFc : F.obj c ∈ isoClosure (F.obj '' AllGraphs) := subset_isoClosure _ ⟨c, hc, rfl⟩
    change mapCFPerm n hn 1 = lamDperm (F.obj c)
    have h1 := hlamD_smul_eq c 1 1 (by simpa using hFc) (fun v => by
      rw [one_smul]; exact (nth_isDesig_cfGraphConfig n hn c v).symm)
    rw [one_smul, inv_one, one_mul] at h1
    exact h1.symm
  · have hFd : F.obj (Gobj d) ∈ isoClosure (F.obj '' AllGraphs) :=
      subset_isoClosure _ ⟨G.obj d, G.obj_mem d hd, rfl⟩
    have hlam : lamDperm d • F.obj (Gobj d) = d := ΛD.iso_mem d hd
    change domPerm (F.obj (Gobj d)) d (lamDperm d) = 1
    ext v
    simp only [domPerm, hFd, hd, hlam, and_self, ↓reduceDIte, Equiv.coe_fn_mk, domPermFun,
      Equiv.Perm.coe_one, id_eq]
    have hinf : {u | isDesig d u}.Infinite := by
      simpa [ofAtomicDiag_atomicDiag] using
        infinite_isDesig_of_mem_cfIsoDiagSet (hcl_sub ⟨d, hd, rfl⟩)
    rw [nth_isDesig_cfGraphConfig, hlamD_eq d hd]
    have hm3 : lambdaCFFun n hn d (3 * v) = Nat.nth (isDesig d) v := by
      simp [lambdaCFFun]
    rw [hm3]
    exact Nat.count_nth_of_infinite hinf v

/-! ### 3. Theorem 4.12 (`theorem:universalcondition`) -/

/-- **Theorem 4.12 (`theorem:universalcondition`)**: For any finite graph `G`, the following are
equivalent:
1. `FreeClass G` is on top for effective bi-interpretability (`OnTopCBF`).
2. `FreeClass G` is on top for infinitary bi-interpretability (`OnTopBBF`).
3. `¬ (FreeClass G ⊆ FreeClass (pathGraph 4))`. -/
theorem universalcondition_tfae {m : ℕ} (G : SimpleGraph (Fin m)) :
    List.TFAE
      [OnTopCBF (FreeClass G),
       OnTopBBF (FreeClass G),
       ¬ (FreeClass G ⊆ FreeClass (pathGraph 4))] := by
  tfae_have 1 → 2 := OnTopCBF.toOnTopBBF
  tfae_have 2 → 3 := fun hbbf hsub =>
    not_onTopBBF_free_pathGraph_four (hbbf.mono hsub)
  tfae_have 3 → 1 := by
    intro hnsub
    have hnotP4 : ¬ Nonempty (G ↪g pathGraph 4) := fun h =>
      hnsub ((forbiddenGH_iff G (pathGraph 4)).mp h)
    rw [induced_pathGraph_four_iff_no_cycle] at hnotP4
    push Not at hnotP4
    by_cases hG : ∃ k ≥ 3, Nonempty (cycleGraph k ↪g G)
    · obtain ⟨k, hk3, hC⟩ := hG
      exact allGraphs_onTopCBF.of_cbfReducible
        (cbfReducible_allGraphs_freeClass_of_cycle hk3 hC)
    · push Not at hG
      obtain ⟨k, hk3, hC⟩ := hnotP4 hG
      have htop_c : OnTopCBF (FreeClass Gᶜ) :=
        allGraphs_onTopCBF.of_cbfReducible
          (cbfReducible_allGraphs_freeClass_of_cycle hk3 hC)
      exact htop_c.of_cbfReducible (cbfReducible_freeClass_compl Gᶜ |>.trans (by
        rw [compl_compl]
        exact CBFReducible.refl (FreeClass G) (isomorphismInvariant_freeClass G)))
  tfae_finish

/-- Equivalence form of Theorem 4.12 for effective bi-interpretability (`OnTopCBF`). -/
theorem onTopCBF_freeClass_iff {m : ℕ} (G : SimpleGraph (Fin m)) :
    OnTopCBF (FreeClass G) ↔ ¬ (FreeClass G ⊆ FreeClass (pathGraph 4)) :=
  (universalcondition_tfae G).out 1 3

/-- Equivalence form of Theorem 4.12 for infinitary bi-interpretability (`OnTopBBF`). -/
theorem onTopBBF_freeClass_iff {m : ℕ} (G : SimpleGraph (Fin m)) :
    OnTopBBF (FreeClass G) ↔ ¬ (FreeClass G ⊆ FreeClass (pathGraph 4)) :=
  (universalcondition_tfae G).out 2 3

end CycleFreeReduction

end Papers.arxiv_2512_09832
