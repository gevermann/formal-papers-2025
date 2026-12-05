module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2511_20771.StretchUpperTriangle

/-!
# Combined Binary Out-Tree Embedding in Stretch Gadgets

Combines `exists_upper_triangle_embed` and `exists_switch_routing` to embed a subdivision of any
binary out-tree `B` rooted at `v` with leaves `range child` into `stretchGadgetArcs`, fixing `v`
and every leaf `child m`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

section CombinedEmbedding

variable {V : Type*} [DecidableEq V]

/-- **Combined Stretch Gadget Embedding (`lem:strfdiffoutfd`, `←` core)**: Given `d ≥ 3`, `v : V`,
injective `child : Fin d → V`, fresh injective `alloc : GadgetVert → V`, and ANY binary out-tree
`B` rooted at `v` with leaf set `range child`, there exists a subdivision `B'` of `B` and a
subdigraph `G_B` of the stretch gadget (`arcs ⊆ stretchGadgetArcs`) with a leaf-respecting
isomorphism `κ : B' ≃_L G_B` fixing `v` and every leaf `child m`. -/
theorem exists_embed_binaryTree_in_stretchGadget [Infinite V] {d : ℕ} (hd : 3 ≤ d) {v : V}
    {child : Fin d → V} {alloc : GadgetVert → V}
    (hchild_inj : Function.Injective child)
    (halloc_fresh : ∀ g, IsGadgetVert d g → alloc g ≠ v ∧ ∀ m : Fin d, alloc g ≠ child m)
    (halloc_inj : ∀ g₁ g₂, IsGadgetVert d g₁ → IsGadgetVert d g₂ → alloc g₁ = alloc g₂ → g₁ = g₂)
    {B : FinDigraph V} (hB : B.IsOutTree) (hBr : B.root hB.isRooted = v)
    (hBL : B.leaves = Finset.univ.image child)
    (hB_bin : ∀ x ∈ B.verts, x ∉ B.leaves → B.outDeg x = 2) :
    ∃ (B' G_B : FinDigraph V) (κ : V → V),
      IsSubdivisionOf B' B ∧
      G_B.verts ⊆ insert v ((Finset.univ.image child) ∪ ((gadgetVertList d).map alloc).toFinset) ∧
      G_B.arcs ⊆ stretchGadgetArcs v hd child alloc ∧
      G_B.leaves = Finset.univ.image child ∧
      IsLeafRespectingIso B' G_B κ ∧
      κ v = v := by
  obtain ⟨B_u, F, φ_u, hsub_u, hF_inj, hF_leaves, hφuv, hφuF, hφu_int, hφu_inj, hφu_arcs⟩ :=
    exists_upper_triangle_embed hd halloc_fresh halloc_inj hB hBr hBL hchild_inj hB_bin
  -- Build permutation `π : Equiv.Perm (Fin d)` satisfying `child (π s) = F s`.
  have hex_m : ∀ s : Fin d, ∃ m : Fin d, child m = F s := fun s => by
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (hBL ▸ hF_leaves s)
    exact ⟨m, hm⟩
  let toFin : Fin d → Fin d := fun s => (hex_m s).choose
  have htoFin_eq : ∀ s, child (toFin s) = F s := fun s => (hex_m s).choose_spec
  have htoFin_inj : Function.Injective toFin := fun s₁ s₂ hEq =>
    hF_inj ((htoFin_eq s₁).symm.trans ((congrArg child hEq).trans (htoFin_eq s₂)))
  let π : Equiv.Perm (Fin d) :=
    Equiv.ofBijective toFin (Finite.injective_iff_bijective.mp htoFin_inj)
  have hπ_eq : ∀ s : Fin d, child (π s) = F s := fun s => htoFin_eq s
  obtain ⟨P, hP_spec, hP_disj⟩ := exists_switch_routing hd π
  -- Subdivide each leaf-incident arc `(parent(F s), F s)` in `B_u` by `(P s).map alloc`, updating
  -- `φ (F s)` from `alloc (rowIn 1 s)` to `F s = child (π s)`!
  have hattach : ∀ (k : ℕ) (hk : k ≤ d),
      ∃ (B_k : FinDigraph V) (φ_k : V → V),
        IsSubdivisionOf B_k B_u ∧
        φ_k v = v ∧
        (∀ s : Fin d, φ_k (F s) = if s.1 < k then F s else alloc (rowIn 1 s.1)) ∧
        (∀ x ∈ B_k.verts, x ≠ v → x ∉ B.leaves →
          ∃ g, IsGadgetVert d g ∧
            ((∀ a b c, g ≠ .w a b c) ∨ ∃ s : Fin d, s.1 < k ∧ g ∈ P s) ∧
            φ_k x = alloc g) ∧
        Set.InjOn φ_k (B_k.verts : Set V) ∧
        (∀ e ∈ B_k.arcs, (φ_k e.1, φ_k e.2) ∈ stretchGadgetArcs v hd child alloc) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨B_u, φ_u, .refl, hφuv, fun s => by simpa using hφuF s, ?_, hφu_inj, hφu_arcs⟩
      intro x hx hxv hxnl
      obtain ⟨g, hg, hnw, hφ⟩ := hφu_int x hx hxv hxnl
      exact ⟨g, hg, Or.inl hnw, hφ⟩
    | succ k' ih =>
      obtain ⟨B_k, φ_k, hsub_k, hφkv, hφkF, hφk_int, hφk_inj, hφk_arcs⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hBk_ot, hBk_L, hBk_root⟩ := (hsub_k.trans hsub_u).isOutTree hB
      have hBk_r : B_k.root hBk_ot.isRooted = v := (hBk_root hBk_ot.isRooted).1.trans hBr
      let s₀ : Fin d := ⟨k', by omega⟩
      have hFs₀_L : F s₀ ∈ B_k.leaves := hBk_L.symm ▸ hF_leaves s₀
      have hFs₀_mem : F s₀ ∈ B_k.verts := (mem_leaves.mp hFs₀_L).1
      have hFs₀_nr : F s₀ ≠ B_k.root hBk_ot.isRooted := by
        intro hr
        have h1 : B_k.outDeg (F s₀) = 0 := (mem_leaves.mp hFs₀_L).2
        have h2 := (hBk_root hBk_ot.isRooted).2
        rw [← hr, h1] at h2
        have hB_card : B.leaves.card = d := by
          rw [hBL, Finset.card_image_of_injective _ hchild_inj, Finset.card_fin]
        have hr_nl : B.root hB.isRooted ∉ B.leaves := by
          intro hrl
          have hsub1 : B.leaves ⊆ {B.root hB.isRooted} := fun ℓ hℓ => by
            have hreach := hB.isDAG.root_reaches hB.isRooted (mem_leaves.mp hℓ).1
            rcases eq_or_ne (B.root hB.isRooted) ℓ with rfl | hne
            · exact Finset.mem_singleton_self _
            · obtain ⟨q, hq, _⟩ := (strictReaches_iff_exists_arc_reaches hB.isDAG).mp ⟨hreach, hne⟩
              exact absurd hq ((outDeg_eq_zero_iff.mp (mem_leaves.mp hrl).2) q)
          have := Finset.card_le_card hsub1; simp at this; omega
        have := hB_bin (B.root hB.isRooted) (B.root_mem_verts hB.isRooted) hr_nl
        omega
      set p := hBk_ot.parent hFs₀_mem hFs₀_nr
      have hpF : (p, F s₀) ∈ B_k.arcs := hBk_ot.parent_arc hFs₀_mem hFs₀_nr
      obtain ⟨hPne, hPnd, hPmem, hPch, hPhd, hPlast⟩ := hP_spec s₀
      let Pv : List V := (P s₀).map alloc
      have hPv_ne : Pv ≠ [] := by simp [Pv, hPne]
      have hPv_nd : Pv.Nodup := hPnd.map_on fun g₁ hg₁ g₂ hg₂ hEq =>
        halloc_inj g₁ g₂ (hPmem g₁ hg₁).1 (hPmem g₂ hg₂).1 hEq
      obtain ⟨B_k', Z, hsub_step, hZlen, hZnd, hZfresh, hBk'v, hspec⟩ :=
        subdiv_arc_by_path hBk_ot hpF hPv_ne hPv_nd
      -- First update `φ_k` at `F s₀` to `F s₀`, then extend along `Z ↦ Pv`!
      let φ_base : V → V := fun x => if x = F s₀ then F s₀ else φ_k x
      obtain ⟨hagree, hget, harcs⟩ := hspec φ_base
      let φ_k' : V → V := fun x =>
        if h : x ∈ Z then Pv[Z.idxOf x]'(by rw [← hZlen]; exact List.idxOf_lt_length_of_mem h)
        else φ_base x
      have hφ_agree : ∀ x ∈ B_k.verts, φ_k' x = φ_base x := hagree
      have hF_surj : ∀ ℓ ∈ B.leaves, ∃ s : Fin d, F s = ℓ := by
        have himg : Finset.univ.image F = B.leaves := by
          refine Finset.eq_of_subset_of_card_le (fun ℓ hℓ => by
            obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hℓ; exact hF_leaves s) ?_
          rw [Finset.card_image_of_injective _ hF_inj, Finset.card_fin, hBL,
            Finset.card_image_of_injective _ hchild_inj, Finset.card_fin]
        intro ℓ hℓ; obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (himg.symm ▸ hℓ); exact ⟨s, hs⟩
      have hv_ne_Fs0 : v ≠ F s₀ := fun h => hFs₀_nr (h.symm.trans hBk_r.symm)
      have hv_mem_Bk : v ∈ B_k.verts := hBk_r ▸ B_k.root_mem_verts hBk_ot.isRooted
      have hφk'v : φ_k' v = v := by
        rw [hφ_agree v hv_mem_Bk]; simp [φ_base, hv_ne_Fs0, hφkv]
      have hφk'F : ∀ s : Fin d, φ_k' (F s) = if s.1 < k' + 1 then F s else alloc (rowIn 1 s.1) := by
        intro s
        have hFs_mem : F s ∈ B_k.verts := (mem_leaves.mp (hBk_L.symm ▸ hF_leaves s)).1
        rw [hφ_agree (F s) hFs_mem]
        by_cases hss : s = s₀
        · subst hss; simp [φ_base, s₀]
        · have hne_F : F s ≠ F s₀ := fun h => hss (hF_inj h)
          have hne_val : s.1 ≠ k' := fun h => hss (Fin.ext h)
          have hiff : s.1 < k' + 1 ↔ s.1 < k' := by omega
          simp [φ_base, hne_F, hφkF s, hiff]
      have hφk'_int : ∀ x ∈ B_k'.verts, x ≠ v → x ∉ B.leaves →
          ∃ g, IsGadgetVert d g ∧
            ((∀ a b c, g ≠ .w a b c) ∨ ∃ s : Fin d, s.1 < k' + 1 ∧ g ∈ P s) ∧
            φ_k' x = alloc g := by
        intro x hx hxv hxnl
        by_cases hxZ : x ∈ Z
        · have hidx : Z.idxOf x < (P s₀).length := by
            have := List.idxOf_lt_length_of_mem hxZ; simp only [Pv, List.length_map] at hZlen; omega
          let g := (P s₀)[Z.idxOf x]'hidx
          have hg_mem : g ∈ P s₀ := List.getElem_mem hidx
          refine ⟨g, (hPmem g hg_mem).1, Or.inr ⟨s₀, by simp [s₀], hg_mem⟩, ?_⟩
          simp only [φ_k', hxZ, ↓reduceDIte, Pv, List.getElem_map, g]
        · have hxBk : x ∈ B_k.verts :=
            (Finset.mem_union.mp (hBk'v ▸ hx)).resolve_right
              (by simpa [List.mem_toFinset] using hxZ)
          have hx_neF : x ≠ F s₀ := fun h => hxnl (h ▸ hF_leaves s₀)
          obtain ⟨g, hg, hcase, hφx⟩ := hφk_int x hxBk hxv hxnl
          refine ⟨g, hg, ?_, ?_⟩
          · rcases hcase with h1 | ⟨s, hs, hgs⟩
            · exact Or.inl h1
            · exact Or.inr ⟨s, by omega, hgs⟩
          · rw [hφ_agree x hxBk]; simp [φ_base, hx_neF, hφx]
      -- Prove injectivity of `φ_k'` on `B_k'.verts`!
      have hφk'_inj : Set.InjOn φ_k' (B_k'.verts : Set V) := by
        intro x hx y hy hφ
        have hmem_x : x ∈ B_k'.verts := hx
        have hmem_y : y ∈ B_k'.verts := hy
        have hval_in_P : ∀ z, (hz : z ∈ Z) → ∃ g ∈ P s₀, φ_k' z = alloc g := fun z hz => by
          have hidx : Z.idxOf z < (P s₀).length := by
            have := List.idxOf_lt_length_of_mem hz; simp only [Pv, List.length_map] at hZlen; omega
          exact ⟨(P s₀)[Z.idxOf z]'hidx, List.getElem_mem hidx, by
            simp [φ_k', hz, Pv, List.getElem_map]⟩
        have hnot_in_P : ∀ z ∈ B_k.verts, φ_k' z ∉ (P s₀).map alloc := by
          intro z hz hmem
          obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hmem
          have hgw := (hPmem g hg).2
          have hgv := (hPmem g hg).1
          by_cases hzv : z = v
          · subst hzv; rw [hφk'v] at hEq; exact (halloc_fresh g hgv).1 hEq
          · by_cases hzL : z ∈ B.leaves
            · obtain ⟨s, rfl⟩ := hF_surj z hzL
              rw [hφk'F s] at hEq
              split_ifs at hEq with hslt
              · rw [← hπ_eq s] at hEq; exact (halloc_fresh g hgv).2 (π s) hEq
              · have hgEq :=
                  halloc_inj g (rowIn 1 s.1) hgv (rowIn_valid hd le_rfl (by omega) s.2) hEq
                have hrow_in : rowIn 1 s.1 ∈ P s :=
                  List.mem_of_head? (hP_spec s).2.2.2.2.1
                have hsne : s ≠ s₀ := fun h => hslt (h ▸ by simp [s₀])
                exact hP_disj s₀ s hsne.symm _ hg (hgEq ▸ hrow_in)
            · have hzZ : z ∉ Z := fun h => hZfresh z h hz
              obtain ⟨g', hg', hcase, hφz⟩ := hφk_int z hz hzv hzL
              have hz_neF : z ≠ F s₀ := fun h => hzL (h ▸ hF_leaves s₀)
              have hφz' : φ_k' z = alloc g' := by
                rw [hφ_agree z hz]; simp [φ_base, hz_neF, hφz]
              rw [hφz'] at hEq
              have hgEq := halloc_inj g g' hgv hg' hEq
              subst hgEq
              rcases hcase with hnw | ⟨s, hslt, hgs⟩
              · obtain ⟨i1, j1, k1, rfl⟩ := hgw; exact hnw i1 j1 k1 rfl
              · have hsne : s ≠ s₀ := fun h => by rw [h] at hslt; simp [s₀] at hslt
                exact hP_disj s₀ s hsne.symm _ hg hgs
        by_cases hxZ : x ∈ Z <;> by_cases hyZ : y ∈ Z
        · have hx_idx : Z.idxOf x < Pv.length := by
            rw [← hZlen]; exact List.idxOf_lt_length_of_mem hxZ
          have hy_idx : Z.idxOf y < Pv.length := by
            rw [← hZlen]; exact List.idxOf_lt_length_of_mem hyZ
          simp only [φ_k', hxZ, hyZ, ↓reduceDIte] at hφ
          have hidx_eq : Z.idxOf x = Z.idxOf y :=
            (List.Nodup.getElem_inj_iff hPv_nd).mp hφ
          have hx_get : Z[Z.idxOf x]'(List.idxOf_lt_length_of_mem hxZ) = x :=
            List.getElem_idxOf (List.idxOf_lt_length_of_mem hxZ)
          have hy_get : Z[Z.idxOf y]'(List.idxOf_lt_length_of_mem hyZ) = y :=
            List.getElem_idxOf (List.idxOf_lt_length_of_mem hyZ)
          rw [← hx_get, ← hy_get]; simp [hidx_eq]
        · exfalso
          have hyBk : y ∈ B_k.verts :=
            (Finset.mem_union.mp (hBk'v ▸ hmem_y)).resolve_right
              (by simpa [List.mem_toFinset] using hyZ)
          obtain ⟨g, hg, hgx⟩ := hval_in_P x hxZ
          exact hnot_in_P y hyBk (List.mem_map.mpr ⟨g, hg, hgx.symm.trans hφ⟩)
        · exfalso
          have hxBk : x ∈ B_k.verts :=
            (Finset.mem_union.mp (hBk'v ▸ hmem_x)).resolve_right
              (by simpa [List.mem_toFinset] using hxZ)
          obtain ⟨g, hg, hgy⟩ := hval_in_P y hyZ
          exact hnot_in_P x hxBk (List.mem_map.mpr ⟨g, hg, hgy.symm.trans hφ.symm⟩)
        · have hxBk : x ∈ B_k.verts :=
            (Finset.mem_union.mp (hBk'v ▸ hmem_x)).resolve_right
              (by simpa [List.mem_toFinset] using hxZ)
          have hyBk : y ∈ B_k.verts :=
            (Finset.mem_union.mp (hBk'v ▸ hmem_y)).resolve_right
              (by simpa [List.mem_toFinset] using hyZ)
          have hfx : φ_k' x = φ_base x := hagree x hxBk
          have hfy : φ_k' y = φ_base y := hagree y hyBk
          rw [hfx, hfy] at hφ
          by_cases hxF : x = F s₀ <;> by_cases hyF : y = F s₀
          · exact hxF.trans hyF.symm
          · exfalso
            simp only [φ_base, hxF, hyF, ↓reduceIte] at hφ
            -- `φ_k y = F s₀ = child (π s₀)`: impossible since `y ≠ F s₀`!
            by_cases hyv : y = v
            · subst hyv; rw [hφkv] at hφ; exact hv_ne_Fs0 hφ.symm
            · by_cases hyL : y ∈ B.leaves
              · obtain ⟨s, rfl⟩ := hF_surj y hyL
                rw [hφkF s] at hφ
                split_ifs at hφ with hslt
                · exact hyF hφ.symm
                · rw [← hπ_eq s₀] at hφ
                  exact (halloc_fresh _ (rowIn_valid hd le_rfl (by omega) s.2)).2 (π s₀) hφ.symm
              · obtain ⟨g, hg, _, hφy⟩ := hφk_int y hyBk hyv hyL
                rw [hφy, ← hπ_eq s₀] at hφ
                exact (halloc_fresh g hg).2 (π s₀) hφ.symm
          · exfalso
            simp only [φ_base, hxF, hyF, ↓reduceIte] at hφ
            by_cases hxv : x = v
            · subst hxv; rw [hφkv] at hφ; exact hv_ne_Fs0 hφ
            · by_cases hxL : x ∈ B.leaves
              · obtain ⟨s, rfl⟩ := hF_surj x hxL
                rw [hφkF s] at hφ
                split_ifs at hφ with hslt
                · exact hxF hφ
                · rw [← hπ_eq s₀] at hφ
                  exact (halloc_fresh _ (rowIn_valid hd le_rfl (by omega) s.2)).2 (π s₀) hφ
              · obtain ⟨g, hg, _, hφx⟩ := hφk_int x hxBk hxv hxL
                rw [hφx, ← hπ_eq s₀] at hφ
                exact (halloc_fresh g hg).2 (π s₀) hφ
          · simp only [φ_base, hxF, hyF, ↓reduceIte] at hφ
            exact hφk_inj hxBk hyBk hφ
      -- Prove arc preservation of `φ_k'` on `B_k'.arcs`!
      have hφk'_arcs : ∀ e ∈ B_k'.arcs,
          (φ_k' e.1, φ_k' e.2) ∈ stretchGadgetArcs v hd child alloc := by
        intro e he
        rcases harcs e he with
          ⟨he_er, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨r, hr, rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
        · obtain ⟨hne, heBk⟩ := Finset.mem_erase.mp he_er
          have he2_ne : e.2 ≠ F s₀ := fun hEq => hne (Prod.ext
            (hBk_ot.eq_parent hFs₀_mem hFs₀_nr (show (e.1, F s₀) ∈ B_k.arcs by
              rw [← hEq]; exact heBk)) hEq)
          have he1_ne : e.1 ≠ F s₀ := fun hEq =>
            (outDeg_eq_zero_iff.mp (mem_leaves.mp hFs₀_L).2) e.2
              (show (F s₀, e.2) ∈ B_k.arcs by rw [← hEq]; exact heBk)
          have h1' : φ_k' e.1 = φ_base e.1 := h1
          have h2' : φ_k' e.2 = φ_base e.2 := h2
          rw [h1', h2']; simp only [φ_base, he1_ne, he2_ne, ↓reduceIte]
          exact hφk_arcs e heBk
        · have h1' : φ_k' p = φ_base p := h1
          have h2' : φ_k' (Z[0]'(by rw [hZlen]; exact List.length_pos_of_ne_nil hPv_ne)) =
              Pv[0]'(List.length_pos_of_ne_nil hPv_ne) := h2
          rw [h1', h2']
          have hp_ne : p ≠ F s₀ := B_k.loopless hpF
          have hP0 : Pv[0]'(List.length_pos_of_ne_nil hPv_ne) = alloc (rowIn 1 s₀.1) := by
            have h0 : (P s₀)[0]'(List.length_pos_of_ne_nil hPne) = rowIn 1 s₀.1 := by
              have := List.head?_eq_some_iff.mp hPhd
              obtain ⟨t, ht⟩ := this
              simp [ht]
            simp [Pv, h0]
          have hφk_Fs0 : φ_k (F s₀) = alloc (rowIn 1 s₀.1) := by simp [hφkF s₀, s₀]
          simp only [φ_base, hp_ne, ↓reduceIte, hP0, ← hφk_Fs0]
          exact hφk_arcs (p, F s₀) hpF
        · have h1' : φ_k' (Z[r]'(by omega)) = Pv[r] := h1
          have h2' : φ_k' (Z[r + 1]'(by omega)) = Pv[r + 1] := h2
          rw [h1', h2']
          have hr' : r + 1 < (P s₀).length := by simpa [Pv] using hr
          simp only [Pv, List.getElem_map]
          rw [mem_stretchGadgetArcs_iff]
          have hg1 : IsGadgetVert d ((P s₀)[r]'(by omega)) := (hPmem _ (List.getElem_mem ..)).1
          have hsucc := isGadgetChain_getElem hPch r hr'
          exact ⟨.inr _, .inl _, hg1, hsucc, rfl⟩
        · have hpos_Pv := List.length_pos_of_ne_nil hPv_ne
          have h1' : φ_k' (Z[Pv.length - 1]'(by omega)) =
              Pv[Pv.length - 1]'(Nat.sub_lt hpos_Pv Nat.zero_lt_one) := h1
          have h2' : φ_k' (F s₀) = φ_base (F s₀) := h2
          rw [h1', h2']
          have hPlast_eq : Pv[Pv.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hPv_ne)
              Nat.zero_lt_one) = alloc (rowOut d (d - 1) (π s₀).1) := by
            have hL : (P s₀)[(P s₀).length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hPne)
                Nat.zero_lt_one) = rowOut d (d - 1) (π s₀).1 := by
              have h1 := List.getLast?_eq_some_getLast hPne
              rw [hPlast, Option.some.injEq] at h1
              rw [← List.getLast_eq_getElem hPne]
              exact h1.symm
            simp [Pv, hL]
          simp only [φ_base, ↓reduceIte, hPlast_eq, ← hπ_eq s₀]
          rw [mem_stretchGadgetArcs_iff]
          exact ⟨.inr (rowOut d (d - 1) (π s₀).1), .inr (π s₀),
            rowOut_valid hd (by omega) le_rfl (π s₀).2, rowOut_to_child hd (π s₀), rfl⟩
      exact ⟨B_k', φ_k', hsub_step.trans hsub_k, hφk'v, hφk'F, hφk'_int, hφk'_inj, hφk'_arcs⟩
  obtain ⟨B', κ, hsub_final, hκv, hκF, hκ_int, hκ_inj, hκ_arcs⟩ := hattach d le_rfl
  have hsub_B : IsSubdivisionOf B' B := hsub_final.trans hsub_u
  obtain ⟨hB'_ot, hB'_L, _⟩ := hsub_B.isOutTree hB
  have hF_surj : ∀ ℓ ∈ B.leaves, ∃ s : Fin d, F s = ℓ := by
    have himg : Finset.univ.image F = B.leaves := by
      refine Finset.eq_of_subset_of_card_le (fun ℓ hℓ => by
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hℓ; exact hF_leaves s) ?_
      rw [Finset.card_image_of_injective _ hF_inj, Finset.card_fin, hBL,
        Finset.card_image_of_injective _ hchild_inj, Finset.card_fin]
    intro ℓ hℓ; obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (himg.symm ▸ hℓ); exact ⟨s, hs⟩
  have hκ_leaf : ∀ ℓ ∈ B'.leaves, κ ℓ = ℓ := by
    intro ℓ hℓ
    obtain ⟨s, rfl⟩ := hF_surj ℓ (hB'_L ▸ hℓ)
    simpa [s.2] using hκF s
  let G_B : FinDigraph V :=
    { verts := B'.verts.image κ
      arcs := B'.arcs.image fun e => (κ e.1, κ e.2)
      fst_mem_verts {a b} h := by
        obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact Finset.mem_image_of_mem κ (B'.fst_mem_verts he)
      snd_mem_verts {a b} h := by
        obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact Finset.mem_image_of_mem κ (B'.snd_mem_verts he)
      loopless {a b} h := by
        obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        intro hloop
        exact B'.loopless he (hκ_inj (B'.fst_mem_verts he) (B'.snd_mem_verts he) hloop) }
  have hG_map_arc : ∀ u ∈ B'.verts, ∀ w ∈ B'.verts, (κ u, κ w) ∈ G_B.arcs ↔ (u, w) ∈ B'.arcs := by
    intro u hu w hw
    simp only [G_B, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨e, he, h1, h2⟩
      have hu' : e.1 = u := hκ_inj (B'.fst_mem_verts he) hu h1
      have hw' : e.2 = w := hκ_inj (B'.snd_mem_verts he) hw h2
      rwa [← hu', ← hw']
    · intro h; exact ⟨(u, w), h, rfl, rfl⟩
  have hG_leaves : B'.leaves = G_B.leaves := by
    ext x
    simp only [mem_leaves, outDeg_eq_zero_iff]
    constructor
    · rintro ⟨hx, hno⟩
      have hκx : κ x = x := hκ_leaf x (mem_leaves.mpr ⟨hx, outDeg_eq_zero_iff.mpr hno⟩)
      refine ⟨hκx ▸ Finset.mem_image_of_mem κ hx, fun w hw => ?_⟩
      obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp hw
      have h1 : κ e.1 = κ x := (congrArg Prod.fst hEq).trans hκx.symm
      have he1 : e.1 = x := hκ_inj (B'.fst_mem_verts he) hx h1
      exact hno e.2 (he1 ▸ he)
    · rintro ⟨hx, hno⟩
      obtain ⟨u, hu, hκu⟩ := Finset.mem_image.mp hx
      have huL : u ∈ B'.leaves := mem_leaves.mpr ⟨hu, outDeg_eq_zero_iff.mpr fun w huw =>
        hno (κ w) (hκu ▸ (hG_map_arc u hu w (B'.snd_mem_verts huw)).mpr huw)⟩
      have hu_eq : u = x := (hκ_leaf u huL).symm.trans hκu
      exact ⟨hu_eq ▸ hu, outDeg_eq_zero_iff.mp (mem_leaves.mp (hu_eq ▸ huL)).2⟩
  have hiso : IsLeafRespectingIso B' G_B κ :=
    { leaves_eq := hG_leaves
      mapsTo _ hv := Finset.mem_image_of_mem κ hv
      injOn := hκ_inj
      surjOn y hy := by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact ⟨x, hx, rfl⟩
      map_arc_iff := hG_map_arc
      leaf_id := hκ_leaf }
  refine ⟨B', G_B, κ, hsub_B, ?_, ?_, by rw [← hiso.leaves_eq, hB'_L, hBL], hiso, hκv⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    by_cases hxv : x = v
    · subst hxv; rw [hκv]; exact Finset.mem_insert_self _ _
    · by_cases hxL : x ∈ B.leaves
      · rw [hκ_leaf x (hB'_L.symm ▸ hxL)]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hBL ▸ hxL))
      · obtain ⟨g, hg, _, hEq⟩ := hκ_int x hx hxv hxL
        rw [hEq]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, (mem_gadgetVertList_iff hd).mpr hg, rfl⟩)))
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    exact hκ_arcs e' he'


end CombinedEmbedding

end Papers.arxiv_2511_20771
