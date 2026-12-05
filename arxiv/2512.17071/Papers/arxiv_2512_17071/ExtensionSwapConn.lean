module

public import Papers.arxiv_2512_17071.ExtensionSwap

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Grid Cross-Swap Connectivity

Formalizes full connectivity (`swapGraph_connected`) of the bridge-gadget subdivided and
cross-swapped graph `swapGraph` (Kun–Tóth `arXiv:2512.17071`, Section 4,
`Graphings_with_few_circulations.tex:442-452`).

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

universe u₁ u₂

section GridConnectivity

variable {V : Type u₁} {ι : Type u₂} [Fintype V] [Fintype ι] [DecidableEq ι]
  {G : SimpleGraph V} {β : ι → V × V → ℚ} {K M_n D_n deg : ℕ}
  [Fintype (CopyStub G β K M_n D_n)]
  (hβ : ∀ b u v, G.Adj u v → β b (v, u) = -β b (u, v)) (hdeg3 : 3 ≤ deg) (hD : 0 < D_n)
  (hβ_bound : ∀ b u v, G.Adj u v → |β b (u, v)| ≤ (M_n : ℚ))
  (hβ_den : ∀ b u v, G.Adj u v → ∃ z : ℤ, β b (u, v) = (z : ℚ) / (D_n : ℚ))
  (C : AssembledCore G β K M_n D_n deg) (W : StubWalkData G ι)

private lemma swapGraph_reachable_of_subdiv {x y : SubdivVert C W}
    (h : (subdivGraph hβ hD hβ_bound hβ_den C W).Reachable x y) :
    (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable x y :=
  (iterEdgeSwapGraph_reachable_of_reachable
    (isValidEdgeSwapList_swapList hβ hdeg3 hD hβ_bound hβ_den C W)
    (fun sw hsw ↦ ⟨swapList_hstay hβ hdeg3 hD hβ_bound hβ_den C W
        (mem_swappedEdges_iff.mpr ⟨sw, hsw, Or.inl rfl⟩),
      swapList_hstay hβ hdeg3 hD hβ_bound hβ_den C W
        (mem_swappedEdges_iff.mpr ⟨sw, hsw, Or.inr rfl⟩)⟩)).1 x y h

private lemma swapGraph_reachable_gadget (rs : BridgeIdx G β K M_n D_n deg)
    (z : GadVert deg (bridgeLen W rs)) :
    (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
      (Sum.inr ⟨rs, z⟩) (Sum.inl (bridgeU C rs)) ∧
    (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
      (Sum.inr ⟨rs, z⟩) (Sum.inl (bridgeV C hD hβ_bound hβ_den rs)) := by
  let emb : gadGraph deg (bridgeLen W rs) (bridgeLen_pos W rs) →g
      subdivGraph hβ hD hβ_bound hβ_den C W :=
    ⟨fun u ↦ Sum.inr ⟨rs, u⟩, fun hadj ↦
      (gadSubdivGraph_adj_inr_inr_same (bridgeLen_pos W) rs _ _).mpr hadj⟩
  have hcon : (gadGraph deg (bridgeLen W rs) (bridgeLen_pos W rs)).Connected :=
    gadGraph_connected (d := deg) (by omega) (bridgeLen_pos W rs)
  have hsubL : (subdivGraph hβ hD hβ_bound hβ_den C W).Reachable
      (Sum.inr ⟨rs, z⟩) (Sum.inr ⟨rs, gadLeft deg (bridgeLen W rs)⟩) :=
    (hcon z _).elim fun w ↦ ⟨w.map emb⟩
  have hsubR : (subdivGraph hβ hD hβ_bound hβ_den C W).Reachable
      (Sum.inr ⟨rs, z⟩) (Sum.inr ⟨rs, gadRight deg (bridgeLen W rs)⟩) :=
    (hcon z _).elim fun w ↦ ⟨w.map emb⟩
  have hL := ((gadSubdivGraph_adj_inl_inr (H := asmGraph hβ hD hβ_bound hβ_den C)
    (eU := bridgeU C) (eV := bridgeV C hD hβ_bound hβ_den) (bridgeLen_pos W)
    (bridgeU C rs) rs (gadLeft deg (bridgeLen W rs))).mpr (Or.inl ⟨rfl, rfl⟩)).symm
  have hR := ((gadSubdivGraph_adj_inl_inr (H := asmGraph hβ hD hβ_bound hβ_den C)
    (eU := bridgeU C) (eV := bridgeV C hD hβ_bound hβ_den) (bridgeLen_pos W)
    (bridgeV C hD hβ_bound hβ_den rs) rs
    (gadRight deg (bridgeLen W rs))).mpr (Or.inr ⟨rfl, rfl⟩)).symm
  exact ⟨swapGraph_reachable_of_subdiv hβ hdeg3 hD hβ_bound hβ_den C W (hsubL.trans hL.reachable),
    swapGraph_reachable_of_subdiv hβ hdeg3 hD hβ_bound hβ_den C W (hsubR.trans hR.reachable)⟩

private lemma swapGraph_reach_V0 (z : SubdivVert C W) :
    ∃ rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n,
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable z (Sum.inl (Sum.inl rx)) := by
  have hasm : ∀ {a b : AsmVert C}, (asmGraph hβ hD hβ_bound hβ_den C).Walk a b →
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable (Sum.inl a) (Sum.inl b) := by
    intro a b w; induction w with
    | nil => exact .refl _
    | @cons a₁ a₂ b' hadj _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases hbr : ∀ rs, s(a₁, a₂) ≠ s(bridgeU C rs, bridgeV C hD hβ_bound hβ_den rs)
      · exact swapGraph_reachable_of_subdiv hβ hdeg3 hD hβ_bound hβ_den C W
          ((gadSubdivGraph_adj_inl_inl (bridgeLen_pos W) a₁ a₂).mpr ⟨hadj, hbr⟩).reachable
      · push Not at hbr; obtain ⟨rs, hrs⟩ := hbr
        have ⟨hl, hr⟩ := swapGraph_reachable_gadget hβ hdeg3 hD hβ_bound hβ_den C W rs
          (gadLeft deg (bridgeLen W rs))
        rcases Sym2.eq_iff.mp hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hl.symm.trans hr
        · exact hr.symm.trans hl
  rcases z with a | ⟨rs, z⟩
  · obtain ⟨r, x, hr⟩ := asm_reach_inl hβ hD hβ_bound hβ_den C a
    exact ⟨(r, x), (hr.elim fun w ↦ hasm w).symm⟩
  · have h1 := (swapGraph_reachable_gadget hβ hdeg3 hD hβ_bound hβ_den C W rs z).1
    rw [bridgeU_def] at h1; exact ⟨(rs.1, rs.2.1.1), h1⟩

omit [Fintype V] [Fintype ι] [DecidableEq ι] [Fintype (CopyStub G β K M_n D_n)] in
include hD in
private lemma boxCopy_reach_stub (b₀ : ι)
    (hb₀_walk : ∀ u : V, ∃ c : G.Walk u u, walkSum (β b₀) c ≠ 0) (x : BoxVert V ι K M_n D_n) :
    ∃ y : BoxVert V ι K M_n D_n,
      (boxCopyGraph G β hβ K M_n D_n).Reachable x y ∧ ∃ v, IsCopyStub G β K M_n D_n (y, v) := by
  have hlift : ∀ {u w : V} (p : G.Walk u w) (y : BoxVert V ι K M_n D_n), y.1 = u →
      (∃ y', (boxCopyGraph G β hβ K M_n D_n).Reachable y y' ∧
        ∃ v, IsCopyStub G β K M_n D_n (y', v)) ∨
      ∃ y', (boxCopyGraph G β hβ K M_n D_n).Reachable y y' ∧ y'.1 = w ∧
        ∀ b, (y'.2 b).1 = (y.2 b).1 + walkSum (β b) p := by
    intro u w p; induction p with
    | nil => intro y hy; exact Or.inr ⟨y, .refl _, hy, fun b ↦ by simp [walkSum_nil]⟩
    | @cons u₁ u₂ w' huv rest ih =>
      intro y hy; subst hy
      by_cases hst : IsCopyStub G β K M_n D_n (y, u₂)
      · exact Or.inl ⟨y, .refl _, u₂, hst⟩
      · have hnl := (isCopyStub_iff_no_lift (hβ := hβ) y u₂).not.mp hst
        push Not at hnl; obtain ⟨y₁, hy₁_eq, hy₁_adj⟩ := hnl huv
        rcases ih y₁ hy₁_eq with ⟨y', hr, v, hv⟩ | ⟨y', hr, hw', hsum⟩
        · exact Or.inl ⟨y', hy₁_adj.reachable.trans hr, v, hv⟩
        · refine Or.inr ⟨y', hy₁_adj.reachable.trans hr, hw', fun b ↦ ?_⟩
          have hd := (boxCopyGraph_adj.mp hy₁_adj).2 b
          rw [hy₁_eq] at hd; rw [hsum b, walkSum_cons]; linarith
  by_contra hno; obtain ⟨c, hc⟩ := hb₀_walk x.1
  have hiter : ∀ n : ℕ, ∃ y : BoxVert V ι K M_n D_n,
      (boxCopyGraph G β hβ K M_n D_n).Reachable x y ∧ y.1 = x.1 ∧
        (y.2 b₀).1 = (x.2 b₀).1 + (n : ℚ) * walkSum (β b₀) c := by
    intro n; induction n with
    | zero => exact ⟨x, .refl _, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨y, hr, hy1, hval⟩ := ih
      rcases hlift c y hy1 with ⟨y', hr', v, hv⟩ | ⟨y', hr', hy', hsum⟩
      · exact absurd ⟨y', hr.trans hr', v, hv⟩ hno
      · exact ⟨y', hr.trans hr', hy', by rw [hsum b₀, hval]; push_cast; ring⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (((K * M_n : ℕ) : ℚ) / |walkSum (β b₀) c|)
  obtain ⟨y, _, _, hval⟩ := hiter n
  have hgt := (div_lt_iff₀ (abs_pos.mpr hc)).mp hn
  have habs : |(y.2 b₀).1 - (x.2 b₀).1| = (n : ℚ) * |walkSum (β b₀) c| := by
    rw [show (y.2 b₀).1 - (x.2 b₀).1 = (n : ℚ) * walkSum (β b₀) c by linarith,
      abs_mul, Nat.abs_cast]
  have := boxCoords_pos hD (x.2 b₀).2; have := boxCoords_le hD (x.2 b₀).2
  have := boxCoords_pos hD (y.2 b₀).2; have := boxCoords_le hD (y.2 b₀).2
  have hbd : |(y.2 b₀).1 - (x.2 b₀).1| ≤ ((K * M_n : ℕ) : ℚ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

omit [Fintype V] [Fintype ι] [DecidableEq ι] [Fintype (CopyStub G β K M_n D_n)] in
include hβ_den in
private lemma copyEquiv_adj_iff (p q : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) :
    (boxCopyUnionGraph G β hβ K M_n (deg ^ 2) D_n).Adj p q ↔
      (boxGraph G β hβ K M_n (deg ^ 2 * D_n)).Adj
        (copyEquiv (Nat.pow_pos (by omega : 1 ≤ deg)) hD p)
        (copyEquiv (Nat.pow_pos (by omega : 1 ≤ deg)) hD q) := by
  have hs : 0 < deg ^ 2 := Nat.pow_pos (by omega)
  constructor
  · intro h; rcases boxCopyUnionGraph_adj.mp h with ⟨hr, hadj⟩
    rw [show q = (p.1, q.2) from Prod.ext hr.symm rfl]
    exact (copyEquiv_slice_adj_iff G β hβ hs hD p.1 p.2 q.2).mpr hadj
  · intro hadj
    have huv : G.Adj p.2.1 q.2.1 := by simpa [copyEquiv_apply_fst] using (boxGraph_adj.mp hadj).1
    have hr : p.1 = q.1 := funext fun b ↦ by
      rcases hβ_den b p.2.1 q.2.1 huv with ⟨z, hz⟩
      have hb := (boxGraph_adj.mp hadj).2 b
      rw [copyEquiv_apply_fst, copyEquiv_apply_fst, copyEquiv_apply_snd, copyEquiv_apply_snd,
        hz] at hb
      exact copyCoordEquiv_eq_coset_of_sub_intDiv hs hD hb
    rw [show q = (p.1, q.2) from Prod.ext hr.symm rfl] at hadj
    exact boxCopyUnionGraph_adj.mpr ⟨hr, (copyEquiv_slice_adj_iff G β hβ hs hD p.1 p.2 q.2).mp hadj⟩

omit [Fintype V] [Fintype ι] [DecidableEq ι] [Fintype (CopyStub G β K M_n D_n)] in
include hβ hβ_den in
private lemma isCopyStub_iff_copyEquiv_fail
    (rx : (ι → Fin (deg ^ 2)) × BoxVert V ι K M_n D_n) (v : V) :
    IsCopyStub G β K M_n D_n (rx.2, v) ↔ G.Adj rx.2.1 v ∧ ∃ b : ι,
      ((copyEquiv (Nat.pow_pos (by omega : 1 ≤ deg)) hD rx).2 b).1 + β b (rx.2.1, v) ≤ 0 ∨
      ((K * M_n : ℕ) : ℚ) <
        ((copyEquiv (Nat.pow_pos (by omega : 1 ≤ deg)) hD rx).2 b).1 + β b (rx.2.1, v) := by
  have hs : 0 < deg ^ 2 := Nat.pow_pos (by omega)
  rw [isCopyStub_iff_no_lift (hβ := hβ)]; refine and_congr_right fun huv ↦ ?_
  have hliff : (∃ x', x'.1 = v ∧ (boxCopyGraph G β hβ K M_n D_n).Adj rx.2 x') ↔
      (∃! y' : BoxVert V ι K M_n (deg ^ 2 * D_n), y'.1 = v ∧
        (boxGraph G β hβ K M_n (deg ^ 2 * D_n)).Adj (copyEquiv hs hD rx) y') := by
    constructor
    · rintro ⟨x', rfl, hadj⟩
      have hadj' := (copyEquiv_slice_adj_iff G β hβ hs hD rx.1 rx.2 x').mpr hadj
      refine ⟨copyEquiv hs hD (rx.1, x'), ⟨copyEquiv_apply_fst hs hD (rx.1, x'), hadj'⟩,
        fun y' ⟨hy1, hyadj⟩ ↦ Prod.ext (hy1.trans (copyEquiv_apply_fst hs hD (rx.1, x')).symm)
          (funext fun b ↦ BoxCoord.ext ?_)⟩
      have h1 := (boxGraph_adj.mp hyadj).2 b; have h2 := (boxGraph_adj.mp hadj').2 b
      rw [hy1, copyEquiv_apply_fst] at h1; rw [copyEquiv_apply_fst, copyEquiv_apply_fst] at h2
      linarith
    · rintro ⟨y', ⟨hy1, hyadj⟩, _⟩
      let rx' := (copyEquiv hs hD).symm y'
      have hcu := (copyEquiv_adj_iff hβ hdeg3 hD hβ_den rx rx').mpr (by simpa [rx'] using hyadj)
      exact ⟨rx'.2, by rw [← copyEquiv_apply_fst hs hD rx']; simpa [rx'] using hy1,
        (boxCopyUnionGraph_adj.mp hcu).2⟩
  rw [hliff, boxGraph_lift_existsUnique_iff_bounds hD ⟨deg ^ 2, mul_comm _ _⟩ hβ_den
    (by simpa [copyEquiv_apply_fst] using huv)]
  push Not; simp only [copyEquiv_apply_fst]
  refine exists_congr fun b ↦ ?_; rw [imp_iff_not_or, not_lt]

private lemma swapGraph_reachable_slide_coord {u v : V}
    (c : ι) (f : ι → BoxCoord K M_n (deg ^ 2 * D_n))
    (q₁ q₂ : BoxCoord K M_n (deg ^ 2 * D_n))
    (hstub : ∀ q : BoxCoord K M_n (deg ^ 2 * D_n),
      min (boxCoordNat q₁) (boxCoordNat q₂) ≤ boxCoordNat q →
      boxCoordNat q ≤ max (boxCoordNat q₁) (boxCoordNat q₂) →
      IsCopyStub G β K M_n D_n
        (((copyEquiv (Nat.pow_pos (by omega : 1 ≤ deg)) hD).symm
          (u, Function.update f c q)).2, v)) :
    (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
      (Sum.inl (Sum.inl ((copyEquiv (Nat.pow_pos (by omega : 1 ≤ deg)) hD).symm
        (u, Function.update f c q₁))))
      (Sum.inl (Sum.inl ((copyEquiv (Nat.pow_pos (by omega : 1 ≤ deg)) hD).symm
        (u, Function.update f c q₂)))) := by
  have hs : 0 < deg ^ 2 := Nat.pow_pos (by omega)
  let mk (q : BoxCoord K M_n (deg ^ 2 * D_n)) := (copyEquiv hs hD).symm (u, Function.update f c q)
  have hup : ∀ (a b : BoxCoord K M_n (deg ^ 2 * D_n)), boxCoordNat a ≤ boxCoordNat b →
      (∀ q : BoxCoord K M_n (deg ^ 2 * D_n), boxCoordNat a ≤ boxCoordNat q →
        boxCoordNat q ≤ boxCoordNat b → IsCopyStub G β K M_n D_n ((mk q).2, v)) →
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
        (Sum.inl (Sum.inl (mk a))) (Sum.inl (Sum.inl (mk b))) := by
    intro a b hab; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
    induction k generalizing a with
    | zero => intro _; have : a = b := boxCoordNat_injective (by omega); subst this; exact .refl _
    | succ k ih =>
      intro hst; have hb_le := boxCoordNat_le b; have ha_pos := boxCoordNat_pos a
      let a' : BoxCoord K M_n (deg ^ 2 * D_n) :=
        ⟨((boxCoordNat a + 1 : ℕ) : ℚ) / ((deg ^ 2 * D_n : ℕ) : ℚ),
          mem_boxCoords_iff.mpr ⟨boxCoordNat a + 1, by omega, by omega, rfl⟩⟩
      have ha'_nat : boxCoordNat a' = boxCoordNat a + 1 := by
        have hsc : (0 : ℚ) < ((deg ^ 2 * D_n : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos hs hD)
        have hqeq : (boxCoordNat a' : ℚ) / ((deg ^ 2 * D_n : ℕ) : ℚ) =
            ((boxCoordNat a + 1 : ℕ) : ℚ) / ((deg ^ 2 * D_n : ℕ) : ℚ) :=
          (boxCoordNat_cast a').trans rfl
        rw [div_left_inj₀ hsc.ne'] at hqeq; exact_mod_cast hqeq
      have hidx : totalCoordIdx (by omega : 1 ≤ deg) hD (mk a) c = boxCoordNat a - 1 := by
        rw [totalCoordIdx_def]
        dsimp only [mk]
        rw [show copyCoordEquiv hs hD
            (((copyEquiv hs hD).symm (u, Function.update f c a)).1 c,
             ((copyEquiv hs hD).symm (u, Function.update f c a)).2.2 c) = a from
          BoxCoord.ext (by
            rw [← copyEquiv_apply_snd hs hD ((copyEquiv hs hD).symm (u, Function.update f c a)) c,
              Equiv.apply_symm_apply]
            simp)]
      have hlt : totalCoordIdx (by omega : 1 ≤ deg) hD (mk a) c + 1 <
          K * M_n * (deg ^ 2 * D_n) := by rw [hidx]; omega
      have hstep_eq : stepUpVert (by omega : 1 ≤ deg) hD c (mk a) hlt = mk a' := by
        apply (copyEquiv hs hD).injective
        rw [stepUpVert_copyEquiv]
        dsimp only [mk]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        refine Prod.ext rfl (funext fun i ↦ ?_)
        by_cases hic : i = c
        · subst hic; simp only [Function.update_self]; apply BoxCoord.ext
          dsimp only [a']; rw [hidx]; congr 1
          exact_mod_cast (by omega : boxCoordNat a - 1 + 2 = boxCoordNat a + 1)
        · simp [Function.update_of_ne hic]
      let rs : BridgeIdx G β K M_n D_n deg :=
        ((mk a).1, ⟨((mk a).2, v), hst a le_rfl (by omega)⟩)
      have hcan : CanStepUp (by omega : 1 ≤ deg) hD c rs :=
        ⟨hlt, by simpa [rs, hstep_eq] using hst a' (by omega) (by omega)⟩
      have hadj_sw : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj
          (gridSwapTuple C W hdeg3 hD c rs hcan).1
          (gridSwapTuple C W hdeg3 hD c rs hcan).2.2.2 :=
        (iterEdgeSwapGraph_adj_iff
          (isValidEdgeSwapList_swapList hβ hdeg3 hD hβ_bound hβ_den C W) _ _).mpr
          (Or.inr ⟨_, (mem_swapList_iff C W hdeg3 hD _).mpr ⟨c, rs, hcan, rfl⟩, Or.inl rfl⟩)
      obtain ⟨z₁, hz₁⟩ := gridSwapTuple_fst_eq C W hdeg3 hD c rs hcan
      have h1 : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
          (gridSwapTuple C W hdeg3 hD c rs hcan).1 (Sum.inl (Sum.inl (rs.1, rs.2.1.1))) := by
        rw [hz₁, ← bridgeU_def C rs]
        exact (swapGraph_reachable_gadget hβ hdeg3 hD hβ_bound hβ_den C W rs z₁).1
      obtain ⟨z₂, hz₂⟩ := gridSwapTuple_fth_eq C W hdeg3 hD c rs hcan
      have h2 : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
          (gridSwapTuple C W hdeg3 hD c rs hcan).2.2.2
          (Sum.inl (Sum.inl (stepUpVert (by omega : 1 ≤ deg) hD c (rs.1, rs.2.1.1)
            (canStepUp_lt _ hD hcan)))) := by
        rw [hz₂]
        have hg := (swapGraph_reachable_gadget hβ hdeg3 hD hβ_bound hβ_den C W
          (stepUpBridge (by omega : 1 ≤ deg) hD c rs hcan) z₂).1
        rw [bridgeU_def, stepUpBridge_fst, stepUpBridge_vert] at hg
        exact hg
      have hsr : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
          (Sum.inl (Sum.inl (mk a))) (Sum.inl (Sum.inl (mk a'))) := by
        simpa [rs, hstep_eq] using (h1.symm.trans hadj_sw.reachable).trans h2
      exact hsr.trans (ih a' (by omega) (by omega) fun q hq1 hq2 ↦ hst q (by omega) hq2)
  rcases le_total (boxCoordNat q₁) (boxCoordNat q₂) with hle | hle
  · exact hup q₁ q₂ hle fun q h1 h2 ↦ hstub q (by rw [min_eq_left hle]; exact h1)
      (by rw [max_eq_right hle]; exact h2)
  · exact (hup q₂ q₁ hle fun q h1 h2 ↦ hstub q (by rw [min_eq_right hle]; exact h1)
      (by rw [max_eq_left hle]; exact h2)).symm

private lemma stub_same_edge_reachable {u v : V} (huv : G.Adj u v)
    (f₁ f₂ : ι → BoxCoord K M_n (deg ^ 2 * D_n))
    (h₁ : ∃ b, (f₁ b).1 + β b (u, v) ≤ 0 ∨ ((K * M_n : ℕ) : ℚ) < (f₁ b).1 + β b (u, v))
    (h₂ : ∃ b, (f₂ b).1 + β b (u, v) ≤ 0 ∨ ((K * M_n : ℕ) : ℚ) < (f₂ b).1 + β b (u, v)) :
    (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
      (Sum.inl (Sum.inl ((copyEquiv (Nat.pow_pos (by omega : 1 ≤ deg)) hD).symm (u, f₁))))
      (Sum.inl (Sum.inl ((copyEquiv (Nat.pow_pos (by omega : 1 ≤ deg)) hD).symm (u, f₂)))) := by
  have hs : 0 < deg ^ 2 := Nat.pow_pos (by omega)
  have hsc : (0 : ℚ) < ((deg ^ 2 * D_n : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.mul_pos hs hD)
  have hmk_stub : ∀ (f : ι → BoxCoord K M_n (deg ^ 2 * D_n)) (b : ι),
      ((f b).1 + β b (u, v) ≤ 0 ∨ ((K * M_n : ℕ) : ℚ) < (f b).1 + β b (u, v)) →
      IsCopyStub G β K M_n D_n (((copyEquiv hs hD).symm (u, f)).2, v) := fun f b hf ↦ by
    rw [isCopyStub_iff_copyEquiv_fail hβ hdeg3 hD hβ_den,
      show ((copyEquiv hs hD).symm (u, f)).2.1 = u by
        rw [← copyEquiv_apply_fst hs hD, Equiv.apply_symm_apply], Equiv.apply_symm_apply]
    exact ⟨huv, b, hf⟩
  have hslide : ∀ (f : ι → BoxCoord K M_n (deg ^ 2 * D_n)) (b c : ι) (_ : c ≠ b)
      (q : BoxCoord K M_n (deg ^ 2 * D_n)),
      ((f b).1 + β b (u, v) ≤ 0 ∨ ((K * M_n : ℕ) : ℚ) < (f b).1 + β b (u, v)) →
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u, f))))
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u, Function.update f c q)))) := by
    intro f b c hcb q hfb
    simpa [Function.update_eq_self] using
      swapGraph_reachable_slide_coord hβ hdeg3 hD hβ_bound hβ_den C W c f (f c) q
        (fun _ _ _ ↦ hmk_stub _ b (by rwa [Function.update_of_ne hcb.symm]))
  have hsame : ∀ (g₁ g₂ : ι → BoxCoord K M_n (deg ^ 2 * D_n)) (b : ι),
      ((g₁ b).1 + β b (u, v) ≤ 0 ∨ ((K * M_n : ℕ) : ℚ) < (g₁ b).1 + β b (u, v)) →
      ((g₂ b).1 + β b (u, v) ≤ 0 ∨ ((K * M_n : ℕ) : ℚ) < (g₂ b).1 + β b (u, v)) →
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u, g₁))))
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u, g₂)))) := by
    intro g₁ g₂ b hg1 hg2
    have h1 : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u, g₁))))
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u, Function.update g₁ b (g₂ b))))) := by
      simpa [Function.update_eq_self] using
        swapGraph_reachable_slide_coord hβ hdeg3 hD hβ_bound hβ_den C W b g₁ (g₁ b) (g₂ b)
          fun r hr1 hr2 ↦ hmk_stub _ b (by
            rw [Function.update_self]
            have hq_le : ∀ {p q : BoxCoord K M_n (deg ^ 2 * D_n)},
                boxCoordNat p ≤ boxCoordNat q → p.1 ≤ q.1 := fun {p q} h ↦ by
              rw [← boxCoordNat_cast p, ← boxCoordNat_cast q]
              exact div_le_div_of_nonneg_right (by exact_mod_cast h) hsc.le
            have hrmin : (g₁ b).1 ≤ r.1 ∨ (g₂ b).1 ≤ r.1 := by
              rcases min_cases (boxCoordNat (g₁ b)) (boxCoordNat (g₂ b)) with ⟨he, _⟩ | ⟨he, _⟩
              · exact Or.inl (hq_le (he ▸ hr1))
              · exact Or.inr (hq_le (he ▸ hr1))
            have hrmax : r.1 ≤ (g₁ b).1 ∨ r.1 ≤ (g₂ b).1 := by
              rcases max_cases (boxCoordNat (g₁ b)) (boxCoordNat (g₂ b)) with ⟨he, _⟩ | ⟨he, _⟩
              · exact Or.inl (hq_le (he ▸ hr2))
              · exact Or.inr (hq_le (he ▸ hr2))
            have := boxCoords_pos (Nat.mul_pos hs hD) (g₁ b).2
            have := boxCoords_le (Nat.mul_pos hs hD) (g₁ b).2
            have := boxCoords_pos (Nat.mul_pos hs hD) (g₂ b).2
            have := boxCoords_le (Nat.mul_pos hs hD) (g₂ b).2
            rcases hg1 with h1 | h1 <;> rcases hg2 with h2 | h2
            · exact Or.inl (by rcases hrmax with h | h <;> linarith)
            · exfalso; linarith
            · exfalso; linarith
            · exact Or.inr (by rcases hrmin with h | h <;> linarith))
    have hind : ∀ (S : Finset ι), b ∉ S →
        (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
          (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u, Function.update g₁ b (g₂ b)))))
          (Sum.inl (Sum.inl ((copyEquiv hs hD).symm
            (u, fun i ↦ if i ∈ S then g₂ i else Function.update g₁ b (g₂ b) i)))) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert c S hcS ih =>
        intro hbS
        have hcb : c ≠ b := fun h ↦ hbS (h ▸ Finset.mem_insert_self _ _)
        have hbnotS : b ∉ S := fun h ↦ hbS (Finset.mem_insert_of_mem h)
        have hstep := hslide (fun i ↦ if i ∈ S then g₂ i else Function.update g₁ b (g₂ b) i)
          b c hcb (g₂ c) (by simpa [hbnotS] using hg2)
        rw [show Function.update (fun i ↦ if i ∈ S then g₂ i else Function.update g₁ b (g₂ b) i)
            c (g₂ c) = fun i ↦ if i ∈ insert c S then g₂ i else Function.update g₁ b (g₂ b) i by
          funext i; by_cases hi : i = c <;> simp [hi]] at hstep
        exact (ih hbnotS).trans hstep
    have hfull := hind (Finset.univ.erase b) (Finset.notMem_erase _ _)
    rw [show (fun i ↦ if i ∈ Finset.univ.erase b then g₂ i else Function.update g₁ b (g₂ b) i) =
        g₂ by funext i; by_cases hi : i = b <;> simp [hi]] at hfull
    exact h1.trans hfull
  obtain ⟨b₁, hb1⟩ := h₁; obtain ⟨b₂, hb2⟩ := h₂
  by_cases hbe : b₁ = b₂
  · subst hbe; exact hsame f₁ f₂ b₁ hb1 hb2
  · exact (hslide f₁ b₁ b₂ (Ne.symm hbe) (f₂ b₂) hb1).trans (hsame _ f₂ b₂ (by simpa using hb2) hb2)

/-- `swapGraph` is connected under `G.Connected`, the 2-coordinate sign-change condition `hβ_grad`,
`2 ≤ K`, `1 ≤ M_n`, and `hb₀_walk` (`tex:442-452`). -/
theorem swapGraph_connected [Nonempty V] (hconn : G.Connected) (hK : 2 ≤ K) (hM : 1 ≤ M_n)
    (hβ_grad : ∀ x : V, ∃ b₁ b₂ : ι, b₁ ≠ b₂ ∧
      (∃ v₁, G.Adj x v₁ ∧ 0 < β b₁ (x, v₁)) ∧ (∃ v₂, G.Adj x v₂ ∧ β b₁ (x, v₂) < 0) ∧
      (∃ v₃, G.Adj x v₃ ∧ 0 < β b₂ (x, v₃)) ∧ (∃ v₄, G.Adj x v₄ ∧ β b₂ (x, v₄) < 0))
    (b₀ : ι) (hb₀_walk : ∀ u : V, ∃ c : G.Walk u u, walkSum (β b₀) c ≠ 0) :
    (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Connected := by
  have hs : 0 < deg ^ 2 := Nat.pow_pos (by omega)
  have hsc : 0 < deg ^ 2 * D_n := Nat.mul_pos hs hD
  have hKM : 1 ≤ K * M_n := Nat.mul_pos (by omega) (by omega)
  let qMin : BoxCoord K M_n (deg ^ 2 * D_n) :=
    ⟨1 / ((deg ^ 2 * D_n : ℕ) : ℚ), mem_boxCoords_iff.mpr ⟨1, le_rfl, Nat.mul_pos hKM hsc, by simp⟩⟩
  let qMax : BoxCoord K M_n (deg ^ 2 * D_n) :=
    ⟨((K * M_n : ℕ) : ℚ), mem_boxCoords_iff.mpr ⟨K * M_n * (deg ^ 2 * D_n), Nat.mul_pos hKM hsc,
      le_rfl, by
        rw [show ((K * M_n * (deg ^ 2 * D_n) : ℕ) : ℚ) =
          ((K * M_n : ℕ) : ℚ) * ((deg ^ 2 * D_n : ℕ) : ℚ) by push_cast; ring,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hsc.ne')]⟩⟩
  have hqMin_fail : ∀ {u v : V} (huv : G.Adj u v) (b : ι), β b (u, v) < 0 →
      qMin.1 + β b (u, v) ≤ 0 := by
    intro u v huv b hneg; obtain ⟨z, hz⟩ := hβ_den b u v huv
    have hD_pos : (0 : ℚ) < (D_n : ℚ) := Nat.cast_pos.mpr hD
    have hz_neg : z ≤ -1 := by
      have : z < 0 := by
        exact_mod_cast (by rw [hz, div_lt_iff₀ hD_pos] at hneg; linarith : (z : ℚ) < 0)
      omega
    have h1 : qMin.1 ≤ 1 / (D_n : ℚ) :=
      one_div_le_one_div_of_le hD_pos (by exact_mod_cast Nat.le_mul_of_pos_left D_n hs)
    have h2 : β b (u, v) ≤ (-1 : ℚ) / (D_n : ℚ) := by
      rw [hz]; exact div_le_div_of_nonneg_right (by exact_mod_cast hz_neg) hD_pos.le
    linarith [show (1 : ℚ) / (D_n : ℚ) + (-1 : ℚ) / (D_n : ℚ) = 0 by ring]
  have hhub : ∀ (u v : V) (f : ι → BoxCoord K M_n (deg ^ 2 * D_n)),
      IsCopyStub G β K M_n D_n (((copyEquiv hs hD).symm (u, f)).2, v) →
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u, f))))
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u, fun _ ↦ qMax)))) := by
    intro u v f hst
    rw [isCopyStub_iff_copyEquiv_fail hβ hdeg3 hD hβ_den,
      show ((copyEquiv hs hD).symm (u, f)).2.1 = u by
        rw [← copyEquiv_apply_fst hs hD, Equiv.apply_symm_apply], Equiv.apply_symm_apply] at hst
    obtain ⟨huv, c, hc⟩ := hst
    obtain ⟨b₁, b₂, hb12, ⟨w₁, hw1, hβ1⟩, _, ⟨w₃, hw3, hβ3⟩, _⟩ := hβ_grad u
    let fmid := Function.update (fun _ : ι ↦ qMax) c (f c)
    have hstep1 := stub_same_edge_reachable hβ hdeg3 hD hβ_bound hβ_den C W huv f fmid
      ⟨c, hc⟩ ⟨c, by simpa [fmid] using hc⟩
    by_cases hcb1 : c = b₁
    · exact hstep1.trans (stub_same_edge_reachable hβ hdeg3 hD hβ_bound hβ_den C W hw3 fmid _
        ⟨b₂, Or.inr (by simp [fmid, hcb1, hb12.symm, qMax, hβ3])⟩
        ⟨b₂, Or.inr (by simp [qMax, hβ3])⟩)
    · exact hstep1.trans (stub_same_edge_reachable hβ hdeg3 hD hβ_bound hβ_den C W hw1 fmid _
        ⟨b₁, Or.inr (by simp [fmid, Ne.symm hcb1, qMax, hβ1])⟩
        ⟨b₁, Or.inr (by simp [qMax, hβ1])⟩)
  have hhub_f : ∀ (u w : V) (hw : G.Adj u w) (f : ι → BoxCoord K M_n (deg ^ 2 * D_n)) (b : ι),
      ((f b).1 + β b (u, w) ≤ 0 ∨ ((K * M_n : ℕ) : ℚ) < (f b).1 + β b (u, w)) →
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u, f))))
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u, fun _ ↦ qMax)))) := fun u w hw f b hfb ↦
    hhub u w f (by
      rw [isCopyStub_iff_copyEquiv_fail hβ hdeg3 hD hβ_den,
        show ((copyEquiv hs hD).symm (u, f)).2.1 = u by
          rw [← copyEquiv_apply_fst hs hD, Equiv.apply_symm_apply], Equiv.apply_symm_apply]
      exact ⟨hw, b, hfb⟩)
  have hadj_hub : ∀ {u v : V}, G.Adj u v →
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u, fun _ ↦ qMax))))
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (v, fun _ ↦ qMax)))) := by
    intro u v huv
    obtain ⟨b₁, _, _, ⟨wu1, hwu1, hβu1⟩, ⟨wu2, hwu2, hβu2⟩, _⟩ := hβ_grad u
    obtain ⟨c₁, c₂, hc12, ⟨wv1, hwv1, hβv1⟩, ⟨wv2, hwv2, hβv2⟩,
      ⟨wv3, hwv3, hβv3⟩, ⟨wv4, hwv4, hβv4⟩⟩ := hβ_grad v
    have hbc : ∃ (b c : ι), b ≠ c ∧
        (∃ w, G.Adj u w ∧ 0 < β b (u, w)) ∧ (∃ w, G.Adj u w ∧ β b (u, w) < 0) ∧
        (∃ w, G.Adj v w ∧ 0 < β c (v, w)) ∧ (∃ w, G.Adj v w ∧ β c (v, w) < 0) :=
      if h : b₁ = c₁ then ⟨b₁, c₂, h ▸ hc12, ⟨wu1, hwu1, hβu1⟩, ⟨wu2, hwu2, hβu2⟩,
        ⟨wv3, hwv3, hβv3⟩, ⟨wv4, hwv4, hβv4⟩⟩
      else ⟨b₁, c₁, h, ⟨wu1, hwu1, hβu1⟩, ⟨wu2, hwu2, hβu2⟩,
        ⟨wv1, hwv1, hβv1⟩, ⟨wv2, hwv2, hβv2⟩⟩
    obtain ⟨b, c, hbc_ne, ⟨wup, hwup, hβup⟩, ⟨wum, hwum, hβum⟩,
      ⟨wvp, hwvp, hβvp⟩, ⟨wvm, hwvm, hβvm⟩⟩ := hbc
    have h2M : (2 * M_n : ℚ) ≤ ((K * M_n : ℕ) : ℚ) := by exact_mod_cast Nat.mul_le_mul_right M_n hK
    have hM1 : (1 : ℚ) ≤ (M_n : ℚ) := by exact_mod_cast hM
    have hqMin_le1 : qMin.1 ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hsc) (by positivity)
    have hmem_add : ∀ (q : BoxCoord K M_n (deg ^ 2 * D_n)) (z : ℤ),
        0 < q.1 + (z : ℚ) / (D_n : ℚ) → q.1 + (z : ℚ) / (D_n : ℚ) ≤ ((K * M_n : ℕ) : ℚ) →
        q.1 + (z : ℚ) / (D_n : ℚ) ∈ boxCoords K M_n (deg ^ 2 * D_n) := fun q z h1 h2 ↦
      (boxCoords_add_intDiv_mem_iff hsc hD ⟨deg ^ 2, mul_comm _ _⟩ q.2 z).mpr ⟨h1, h2⟩
    have hshift : ∀ (i : ι), ∃ (qu qv : BoxCoord K M_n (deg ^ 2 * D_n)),
        qv.1 - qu.1 = β i (u, v) ∧
        (i ≠ c → (β i (u, v) ≤ 0 → qu = qMax) ∧ (0 < β i (u, v) → qu = qMin)) ∧
        (i = c → (0 ≤ β i (u, v) → qv = qMax) ∧ (β i (u, v) < 0 → qv = qMin)) := by
      intro i; obtain ⟨z, hz⟩ := hβ_den i u v huv; have hbd := abs_le.mp (hβ_bound i u v huv)
      by_cases hic : i = c
      · by_cases hnn : 0 ≤ β i (u, v)
        · exact ⟨⟨qMax.1 - β i (u, v), by
            simpa [hz, neg_div, sub_eq_add_neg] using hmem_add qMax (-z)
              (by rw [Int.cast_neg, neg_div, ← hz]; dsimp [qMax]; linarith)
              (by rw [Int.cast_neg, neg_div, ← hz]; dsimp [qMax]; linarith)⟩, qMax,
            by ring, fun h ↦ absurd hic h, fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ absurd h (not_lt.mpr hnn)⟩⟩
        · push Not at hnn
          exact ⟨⟨qMin.1 - β i (u, v), by
            simpa [hz, neg_div, sub_eq_add_neg] using hmem_add qMin (-z)
              (by rw [Int.cast_neg, neg_div, ← hz]; have := boxCoords_pos hsc qMin.2; linarith)
              (by rw [Int.cast_neg, neg_div, ← hz]; linarith)⟩, qMin,
            by ring, fun h ↦ absurd hic h, fun _ ↦ ⟨fun h ↦ absurd h (not_le.mpr hnn), fun _ ↦ rfl⟩⟩
      · by_cases hnp : β i (u, v) ≤ 0
        · exact ⟨qMax, ⟨qMax.1 + β i (u, v), by
            simpa [hz] using hmem_add qMax z (by rw [← hz]; dsimp [qMax]; linarith)
              (by rw [← hz]; dsimp [qMax]; linarith)⟩, by ring,
            fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ absurd h (not_lt.mpr hnp)⟩, fun h ↦ absurd h hic⟩
        · push Not at hnp
          exact ⟨qMin, ⟨qMin.1 + β i (u, v), by
            simpa [hz] using hmem_add qMin z
              (by rw [← hz]; have := boxCoords_pos hsc qMin.2; linarith) (by rw [← hz]; linarith)⟩,
            by ring, fun _ ↦ ⟨fun h ↦ absurd h (not_le.mpr hnp), fun _ ↦ rfl⟩, fun h ↦ absurd h hic⟩
    choose fu fv hdiff hfu hfv using hshift
    have hadj_sw : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Adj
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u, fu))))
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (v, fv)))) := by
      rw [(swap_inl_clean hβ hdeg3 hD hβ_bound hβ_den C W).1,
        copyEquiv_adj_iff hβ hdeg3 hD hβ_den, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact boxGraph_adj.mpr ⟨huv, hdiff⟩
    have hru := if hnp : β b (u, v) ≤ 0 then
      hhub_f u wup hwup fu b (Or.inr (by rw [(hfu b hbc_ne).1 hnp]; dsimp [qMax]; linarith))
      else hhub_f u wum hwum fu b
        (Or.inl (by rw [(hfu b hbc_ne).2 (lt_of_not_ge hnp)]; exact hqMin_fail hwum b hβum))
    have hrv := if hnn : 0 ≤ β c (u, v) then
      hhub_f v wvp hwvp fv c (Or.inr (by rw [(hfv c rfl).1 hnn]; dsimp [qMax]; linarith))
      else hhub_f v wvm hwvm fv c
        (Or.inl (by rw [(hfv c rfl).2 (lt_of_not_ge hnn)]; exact hqMin_fail hwvm c hβvm))
    exact (hru.symm.trans hadj_sw.reachable).trans hrv
  have hwalk_hub : ∀ {a b : V}, G.Walk a b →
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (a, fun _ ↦ qMax))))
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (b, fun _ ↦ qMax)))) := by
    intro a b p
    induction p with | nil => exact .refl _ | cons h _ ih => exact (hadj_hub h).trans ih
  obtain ⟨u₀⟩ := ‹Nonempty V›
  let z₀ : SubdivVert C W := Sum.inl (Sum.inl ((copyEquiv hs hD).symm (u₀, fun _ ↦ qMax)))
  have hreach_z0 : ∀ z : SubdivVert C W,
      (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable z z₀ := by
    intro z
    obtain ⟨⟨r, x⟩, hrx⟩ := swapGraph_reach_V0 hβ hdeg3 hD hβ_bound hβ_den C W z
    obtain ⟨y, hxy, v, hv⟩ := boxCopy_reach_stub hβ hD b₀ hb₀_walk x
    have hry : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
        (Sum.inl (Sum.inl (r, x))) (Sum.inl (Sum.inl (r, y))) :=
      hxy.elim fun w ↦ ⟨w.map ⟨fun a ↦ Sum.inl (Sum.inl (r, a)),
        fun ha ↦ ((swap_inl_clean hβ hdeg3 hD hβ_bound hβ_den C W).1 _ _).mpr
          (boxCopyUnionGraph_adj.mpr ⟨rfl, ha⟩)⟩⟩
    let fy := (copyEquiv hs hD (r, y)).2
    have hry_eq : (copyEquiv hs hD).symm (y.1, fy) = (r, y) := by
      have : (y.1, fy) = copyEquiv hs hD (r, y) :=
        Prod.ext (copyEquiv_apply_fst hs hD (r, y)).symm rfl
      rw [this, Equiv.symm_apply_apply]
    have hstub_hub : (swapGraph hβ hdeg3 hD hβ_bound hβ_den C W).Reachable
        (Sum.inl (Sum.inl (r, y)))
        (Sum.inl (Sum.inl ((copyEquiv hs hD).symm (y.1, fun _ ↦ qMax)))) := by
      rw [← hry_eq]; exact hhub y.1 v fy (by simpa [hry_eq] using hv)
    exact ((hrx.trans hry).trans hstub_hub).trans ((hconn y.1 u₀).elim fun p ↦ hwalk_hub p)
  exact @SimpleGraph.Connected.mk _ _ (fun x y ↦ (hreach_z0 x).trans (hreach_z0 y).symm) ⟨z₀⟩

end GridConnectivity

end Papers.arxiv_2512_17071
