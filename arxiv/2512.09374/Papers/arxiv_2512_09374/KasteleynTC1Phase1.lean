module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.KasteleynTC1Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kasteleyn `TC¹` Semantic Evaluation: Graph Bridges and Phases 1–2

Establishes the graph-theoretic bridges between `P.rot` and `Fin (kasD Ecap)` matrices together
with the semantic correctness of Phases 1 and 2 of `kasteleynOriBlock`.
-/

public section

namespace Papers.arxiv_2512_09374

open Cslib Cslib.Complexity Cslib.Complexity.Graph Equiv Equiv.Perm

/-! ### 1. Graph-Theoretic Bridges Between `P.rot` and `Fin (kasD Ecap)` Matrices -/

section KasGraphBridges

/-- Active dart-next Boolean matrix on `Fin (kasD Ecap)`. -/
@[expose] def kasFaceNextMat {m Ecap : ℕ} (P : SimplePlanarGraph m) :
    Fin (kasD Ecap) → Fin (kasD Ecap) → Bool :=
  fun d d' => decide (∃ hd : d.val < 2 * P.graph.edges.length,
    (P.rot.faceNext (dartOfIdx hd)).index = d'.val)

/-- Dual adjacency Boolean matrix on `Fin (kasD Ecap)` indexed by canonical `faceId`s. -/
@[expose] def kasDualAdjMat {m Ecap : ℕ} (P : SimplePlanarGraph m) :
    Fin (kasD Ecap) → Fin (kasD Ecap) → Bool :=
  fun f g => decide (f ≠ g ∧ ∃ d : Dart P.graph,
    P.rot.faceId d = f.val ∧ P.rot.faceId d.reverse = g.val)

/-- Parent-face Boolean relation matrix on `Fin (kasD Ecap)` indexed by canonical `faceId`s. -/
@[expose] noncomputable def kasParentFaceMat {m Ecap : ℕ} (P : SimplePlanarGraph m) :
    Fin (kasD Ecap) → Fin (kasD Ecap) → Bool :=
  fun f g => @decide (∃ f' g' : P.rot.Face, faceIdOf P f' = f.val ∧ faceIdOf P g' = g.val ∧
    (detBfsDualSpanningForest P).parentFace f' = some g') (Classical.propDecidable _)

theorem kasParentFaceMat_apply {m Ecap : ℕ} (P : SimplePlanarGraph m) (f g : Fin (kasD Ecap)) :
    kasParentFaceMat (Ecap := Ecap) P f g =
      @decide (∃ f' g' : P.rot.Face, faceIdOf P f' = f.val ∧ faceIdOf P g' = g.val ∧
        (detBfsDualSpanningForest P).parentFace f' = some g') (Classical.propDecidable _) := rfl

private theorem sameCycle_iff_exists_iterate {α : Type*} [Finite α] (σ : Perm α) (a b : α) :
    σ.SameCycle a b ↔ ∃ k : ℕ, σ^[k] a = b := by
  constructor
  · rintro ⟨z, rfl⟩
    have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    let k : ℕ := (z % (n : ℤ)).toNat
    have hk : (k : ℤ) = z % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hn)))
    have hz : z = (n : ℤ) * (z / (n : ℤ)) + (k : ℤ) := by
      have := Int.mul_ediv_add_emod z (n : ℤ); omega
    refine ⟨k, ?_⟩
    rw [← Perm.coe_pow, ← zpow_natCast]
    have h1 : σ ^ z = σ ^ ((n : ℤ) * (z / (n : ℤ)) + (k : ℤ)) := congrArg (σ ^ ·) hz
    rw [zpow_add, zpow_mul, zpow_natCast, hpow, one_zpow, one_mul] at h1
    exact congrArg (fun f : Perm α => f a) h1.symm
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast, Perm.coe_pow]

private theorem kasFaceNextMat_reflTransGen_iff {m Ecap : ℕ} (P : SimplePlanarGraph m)
    (hE : P.graph.edges.length ≤ Ecap) {d d' : Fin (kasD Ecap)}
    (hd : d.val < 2 * P.graph.edges.length) :
    Relation.ReflTransGen (fun a b => kasFaceNextMat P a b = true) d d' ↔
      ∃ hd' : d'.val < 2 * P.graph.edges.length,
        P.rot.faceNext.SameCycle (dartOfIdx hd) (dartOfIdx hd') := by
  constructor
  · intro hrt
    induction hrt with
    | refl => exact ⟨hd, SameCycle.rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hb, hsc⟩ := ih
      simp only [kasFaceNextMat, decide_eq_true_eq] at hbc
      obtain ⟨hb', hstep⟩ := hbc
      have hc : c.val < 2 * P.graph.edges.length :=
        hstep ▸ dart_index_lt (P.rot.faceNext (dartOfIdx hb'))
      refine ⟨hc, hsc.trans ?_⟩
      have heq : dartOfIdx hc = P.rot.faceNext (dartOfIdx hb) := by
        apply (Dart.indexEquiv P.graph).injective; apply Fin.ext
        change (dartOfIdx hc).index = (P.rot.faceNext (dartOfIdx hb)).index
        rw [dartOfIdx_index, ← hstep]
      rw [heq]; exact ⟨1, by simp⟩
  · rintro ⟨hd', hsc⟩
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_iterate P.rot.faceNext _ _).mp hsc
    have hwalk : ∀ n (a : Dart P.graph),
        Relation.ReflTransGen (fun u v : Fin (kasD Ecap) => kasFaceNextMat P u v = true)
          ⟨a.index, lt_of_lt_of_le (dart_index_lt a) (by dsimp only [kasD_eq]; omega)⟩
          ⟨(P.rot.faceNext^[n] a).index,
            lt_of_lt_of_le (dart_index_lt (P.rot.faceNext^[n] a)) (by dsimp only [kasD_eq]; omega)⟩
              := by
      intro n a
      induction n with
      | zero => exact Relation.ReflTransGen.refl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine Relation.ReflTransGen.tail ih ?_
        simp only [kasFaceNextMat, decide_eq_true_eq]
        refine ⟨dart_index_lt (P.rot.faceNext^[n] a), ?_⟩
        rw [dartOfIdx_eq_of_index]
    have h1 := hwalk k (dartOfIdx hd)
    rw [hk] at h1
    have hd_eq : (⟨(dartOfIdx hd).index,
        lt_of_lt_of_le (dart_index_lt (dartOfIdx hd)) (by dsimp only [kasD_eq]; omega)⟩ :
        Fin (kasD Ecap)) = d :=
      Fin.ext (dartOfIdx_index hd)
    have hd'_eq : (⟨(dartOfIdx hd').index,
        lt_of_lt_of_le (dart_index_lt (dartOfIdx hd')) (by dsimp only [kasD_eq]; omega)⟩ :
        Fin (kasD Ecap)) = d' :=
      Fin.ext (dartOfIdx_index hd')
    rwa [hd_eq, hd'_eq] at h1

private theorem kas_faceOf_iff {m Ecap : ℕ} (P : SimplePlanarGraph m)
    (hE : P.graph.edges.length ≤ Ecap) (d f : Fin (kasD Ecap)) :
    (d.val / 2 < P.graph.edges.length ∧
      Relation.ReflTransGen (fun a b => kasFaceNextMat P a b = true) d f ∧
      ∀ f' : Fin (kasD Ecap), f'.val < f.val →
        ¬ Relation.ReflTransGen (fun a b => kasFaceNextMat P a b = true) d f') ↔
      ∃ hd : d.val < 2 * P.graph.edges.length, P.rot.faceId (dartOfIdx hd) = f.val := by
  constructor
  · rintro ⟨hdiv, hrt, hmin⟩
    have hd : d.val < 2 * P.graph.edges.length := by omega
    obtain ⟨hf, hsc⟩ := (kasFaceNextMat_reflTransGen_iff P hE hd).mp hrt
    refine ⟨hd, ?_⟩
    obtain ⟨e, he_idx, hde, hrep⟩ := P.rot.faceId_spec (dartOfIdx hd)
    have hle1 : P.rot.faceId (dartOfIdx hd) ≤ f.val := by
      have h1 : e.index ≤ (dartOfIdx hf).index := hrep (dartOfIdx hf) (hde.symm.trans hsc)
      rwa [he_idx, dartOfIdx_index] at h1
    have hle2 : f.val ≤ P.rot.faceId (dartOfIdx hd) := by
      by_contra hlt
      let f' : Fin (kasD Ecap) := ⟨P.rot.faceId (dartOfIdx hd),
        lt_of_lt_of_le (P.rot.faceId_lt _) (by dsimp only [kasD_eq]; omega)⟩
      have hrt' : Relation.ReflTransGen (fun a b => kasFaceNextMat P a b = true) d f' := by
        rw [kasFaceNextMat_reflTransGen_iff P hE hd]
        refine ⟨P.rot.faceId_lt _, ?_⟩
        have heq : dartOfIdx (G := P.graph) (P.rot.faceId_lt (dartOfIdx hd)) = e := by
          apply (Dart.indexEquiv P.graph).injective; apply Fin.ext
          change (dartOfIdx (G := P.graph) (P.rot.faceId_lt (dartOfIdx hd))).index = e.index
          rw [dartOfIdx_index, he_idx]
        rw [heq]; exact hde
      exact hmin f' (by dsimp [f']; omega) hrt'
    omega
  · rintro ⟨hd, hfid⟩
    have hdiv : d.val / 2 < P.graph.edges.length := by omega
    obtain ⟨e, he_idx, hde, hrep⟩ := P.rot.faceId_spec (dartOfIdx hd)
    have hf : f.val < 2 * P.graph.edges.length := hfid ▸ P.rot.faceId_lt _
    have hrt : Relation.ReflTransGen (fun a b => kasFaceNextMat P a b = true) d f := by
      rw [kasFaceNextMat_reflTransGen_iff P hE hd]
      refine ⟨hf, ?_⟩
      have heq : dartOfIdx hf = e := by
        apply (Dart.indexEquiv P.graph).injective; apply Fin.ext
        change (dartOfIdx hf).index = e.index
        rw [dartOfIdx_index, he_idx, hfid]
      rw [heq]; exact hde
    refine ⟨hdiv, hrt, fun f' hf'_lt hrt' => ?_⟩
    obtain ⟨hf', hsc'⟩ := (kasFaceNextMat_reflTransGen_iff P hE hd).mp hrt'
    have hle : e.index ≤ (dartOfIdx hf').index := hrep (dartOfIdx hf') (hde.symm.trans hsc')
    rw [he_idx, hfid, dartOfIdx_index] at hle
    omega

private theorem kasDualAdjMat_eq_true_iff {m Ecap : ℕ} (P : SimplePlanarGraph m)
    (f g : Fin (kasD Ecap)) :
    kasDualAdjMat P f g = true ↔
      ∃ hf : f.val ∈ P.rot.dualGraph.vertices, ∃ hg : g.val ∈ P.rot.dualGraph.vertices,
        P.rot.dualGraph.induced.Adj ⟨f.val, hf⟩ ⟨g.val, hg⟩ := by
  simp only [kasDualAdjMat, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, d, hdf, hdg⟩
    have hf : f.val ∈ P.rot.dualGraph.vertices := by
      have := faceIdOf_mem_dualVertices P (Quotient.mk _ d)
      rwa [faceIdOf_mk, hdf] at this
    have hg : g.val ∈ P.rot.dualGraph.vertices := by
      have := faceIdOf_mem_dualVertices P (Quotient.mk _ d.reverse)
      rwa [faceIdOf_mk, hdg] at this
    refine ⟨hf, hg, fun heq => hne (Fin.ext heq), ?_⟩
    rcases d with ⟨e, b⟩
    cases b with
    | false =>
      left
      change (f.val, g.val) ∈ List.ofFn fun i : Fin P.graph.edges.length =>
        (P.rot.faceId (i, false), P.rot.faceId (i, true))
      rw [List.mem_ofFn]
      exact ⟨e, Prod.ext hdf hdg⟩
    | true =>
      right
      change (g.val, f.val) ∈ List.ofFn fun i : Fin P.graph.edges.length =>
        (P.rot.faceId (i, false), P.rot.faceId (i, true))
      rw [List.mem_ofFn]
      exact ⟨e, Prod.ext hdg hdf⟩
  · rintro ⟨hf, hg, hadj⟩
    refine ⟨fun heq => hadj.1 (congrArg Fin.val heq), ?_⟩
    rcases hadj.2 with h1 | h1
    · obtain ⟨e, he⟩ := List.mem_ofFn.mp h1
      exact ⟨(e, false), (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩
    · obtain ⟨e, he⟩ := List.mem_ofFn.mp h1
      exact ⟨(e, true), (Prod.mk.inj he).2, (Prod.mk.inj he).1⟩

theorem kasDualAdj_walk_iff {m Ecap : ℕ} (P : SimplePlanarGraph m)
    (hE : P.graph.edges.length ≤ Ecap) (t : ℕ) (f g : Fin (kasD Ecap))
    (hf : f.val ∈ P.rot.dualGraph.vertices) :
    (∃ u : Fin (t + 1) → Fin (kasD Ecap), u 0 = f ∧ u (Fin.last t) = g ∧
      ∀ r : Fin t, u r.castSucc = u r.succ ∨ kasDualAdjMat P (u r.castSucc) (u r.succ) = true) ↔
      ∃ hg : g.val ∈ P.rot.dualGraph.vertices,
        ∃ p : P.rot.dualGraph.induced.Walk ⟨f.val, hf⟩ ⟨g.val, hg⟩, p.length ≤ t := by
  induction t generalizing f hf with
  | zero =>
    constructor
    · rintro ⟨u, h0, hl, _⟩
      have hfg : f = g := h0.symm.trans hl
      subst hfg
      exact ⟨hf, SimpleGraph.Walk.nil, le_rfl⟩
    · rintro ⟨hg, p, hp⟩
      have h0 : p.length = 0 := Nat.le_zero.mp hp
      have hfg : f = g := Fin.ext (congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero h0))
      subst hfg
      exact ⟨fun _ => f, rfl, rfl, fun r => Fin.elim0 r⟩
  | succ t ih =>
    constructor
    · rintro ⟨u, h0, hl, hust⟩
      have hstep0 := hust 0
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, h0] at hstep0
      rcases hstep0 with heq | hadj
      · obtain ⟨hg, p, hp⟩ := (ih f hf).mp ⟨fun r => u r.succ, heq.symm, by simpa using hl,
          fun r => by simpa only [Fin.castSucc_succ] using hust r.succ⟩
        exact ⟨hg, p, hp.trans (Nat.le_succ _)⟩
      · obtain ⟨_, h1v, hadj1⟩ := (kasDualAdjMat_eq_true_iff P f (u 1)).mp hadj
        obtain ⟨hg, p, hp⟩ := (ih (u 1) h1v).mp ⟨fun r => u r.succ, rfl, by simpa using hl,
          fun r => by simpa only [Fin.castSucc_succ] using hust r.succ⟩
        exact ⟨hg, SimpleGraph.Walk.cons hadj1 p, by simp; omega⟩
    · rintro ⟨hg, p, hp⟩
      have haux : ∀ (u v : {x // x ∈ P.rot.dualGraph.vertices})
          (q : P.rot.dualGraph.induced.Walk u v),
          u.val = f.val → v.val = g.val → q.length ≤ t + 1 →
          ∃ u' : Fin (t + 2) → Fin (kasD Ecap), u' 0 = f ∧ u' (Fin.last (t + 1)) = g ∧
            ∀ r : Fin (t + 1), u' r.castSucc = u' r.succ ∨
              kasDualAdjMat P (u' r.castSucc) (u' r.succ) = true := by
        intro u v q hu hv hq
        cases q with
        | nil =>
          have hfg : f = g := Fin.ext (hu.symm.trans hv)
          subst hfg; exact ⟨fun _ => f, rfl, rfl, fun _ => Or.inl rfl⟩
        | @cons _ w _ hadj p' =>
          have hw_lt : w.val < kasD Ecap := by
            obtain ⟨d, hd⟩ := P.rot.dualGraph_no_isolates w.val w.2
            have hd' := P.rot.vertex_dualDartEquiv (P.rot.dualDartEquiv.symm d)
            rw [Equiv.apply_symm_apply, hd] at hd'
            have hlt := P.rot.faceId_lt (P.rot.dualDartEquiv.symm d)
            dsimp only [kasD_eq]; omega
          let wf : Fin (kasD Ecap) := ⟨w.val, hw_lt⟩
          have hlen' : p'.length ≤ t := by simp only [SimpleGraph.Walk.length_cons] at hq; omega
          have hv_eq : v = ⟨g.val, hv ▸ v.2⟩ := Subtype.ext hv
          obtain ⟨u', hu0, hul, hust⟩ :=
            (ih wf w.2).mpr ⟨hv ▸ v.2, p'.copy rfl hv_eq, by simpa using hlen'⟩
          refine ⟨Fin.cons f u', rfl, by simp [hul], fun r => ?_⟩
          refine Fin.cases ?_ (fun r' => ?_) r
          · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hu0]
            have hadj' : P.rot.dualGraph.induced.Adj ⟨f.val, hf⟩ w := by
              have : (⟨f.val, hf⟩ : {x // x ∈ P.rot.dualGraph.vertices}) = u :=
                Subtype.ext hu.symm
              rwa [this]
            exact Or.inr ((kasDualAdjMat_eq_true_iff P f wf).mpr ⟨hf, w.2, hadj'⟩)
          · simpa only [Fin.castSucc_succ, Fin.cons_succ] using hust r'
      exact haux ⟨f.val, hf⟩ ⟨g.val, hg⟩ p rfl rfl hp

theorem kasParentFaceMat_reflTransGen_iff {m Ecap : ℕ} (P : SimplePlanarGraph m)
    (hE : P.graph.edges.length ≤ Ecap) (f g : P.rot.Face) :
    Relation.ReflTransGen (fun a b : Fin (kasD Ecap) => kasParentFaceMat P a b = true)
        ⟨faceIdOf P g, (by have := faceIdOf_lt P g; unfold kasD; omega)⟩
        ⟨faceIdOf P f, (by have := faceIdOf_lt P f; unfold kasD; omega)⟩ ↔
      (detBfsDualSpanningForest P).inSubtree f g := by
  classical
  constructor
  · intro hrt
    have hgen : ∀ (a b : Fin (kasD Ecap)),
        Relation.ReflTransGen (fun x y => kasParentFaceMat P x y = true) a b →
        ∀ (fa fb : P.rot.Face), faceIdOf P fa = a.val → faceIdOf P fb = b.val →
          (detBfsDualSpanningForest P).inSubtree fb fa := by
      intro a b h
      induction h with
      | refl =>
        intro fa fb ha hb
        have hfeq := faceIdOf_injective P (ha.trans hb.symm)
        subst hfeq; exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
        intro fa fz ha hz
        simp only [kasParentFaceMat, decide_eq_true_eq] at hyz
        obtain ⟨fy, fz', hfy, hfz', hpf⟩ := hyz
        have hzeq := faceIdOf_injective P (hfz'.trans hz.symm)
        subst hzeq
        exact Relation.ReflTransGen.tail (ih fa fy ha hfy) hpf
    exact hgen _ _ hrt g f rfl rfl
  · intro hsub
    induction hsub with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih =>
      refine Relation.ReflTransGen.tail ih ?_
      simp only [kasParentFaceMat, decide_eq_true_eq]
      exact ⟨y, z, rfl, rfl, hyz⟩

end KasGraphBridges

/-! ### 2. Modular Phase-by-Phase Evaluation of `kasteleynOriBlock` -/

section KasEval

theorem kasOffPE_lt_kasWimm (Ecap : ℕ) : kasOffPE Ecap < kasWimm Ecap := by
  have := kasCarryEnd_lt_kasWimm Ecap; dsimp only [kasCarryEnd_eq] at this; omega

theorem kas_not_decide (P : Prop) [Decidable P] : (!decide P) = decide (¬ P) := by
  by_cases h : P <;> simp [h]

theorem sum_single_fin {W : ℕ} (y : Fin W → Bool) (s0 : ℕ) (hs0 : s0 < W) :
    (∑ src : Fin W, (if src.val = s0 then 1 else 0) * (y src).toNat) = (y ⟨s0, hs0⟩).toNat := by
  rw [Finset.sum_eq_single ⟨s0, hs0⟩]
  · simp
  · intro src _ hne; simp [show src.val ≠ s0 from fun h => hne (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem bool_one_le_toNat (b : Bool) : decide (1 ≤ b.toNat) = b := by
  cases b <;> rfl

theorem one_le_sum_of_mem {α : Type*} [Fintype α] {f : α → ℕ} (w : α) (hw : 1 ≤ f w) :
    1 ≤ ∑ x : α, f x :=
  hw.trans (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))

theorem boolMatWire_decode {s q i j : ℕ} (hi : i < s) (hj : j < s) :
    boolMatWire s q i j / s / s = q ∧
    boolMatWire s q i j / s % s = i ∧
    boolMatWire s q i j % s = j := by
  have hs : 0 < s := by omega
  dsimp only [boolMatWire_eq]
  have hm : ((q * s + i) * s + j) % s = j := mul_add_mod_right hj
  have hd : ((q * s + i) * s + j) / s = q * s + i := mul_add_div_right hs hj
  exact ⟨by rw [hd]; exact mul_add_div_right hs hi, by rw [hd]; exact mul_add_mod_right hi, hm⟩

/-- Evaluates `kasImmStage Ecap`: preserves bank 0 (`< kasWimm Ecap`) identically and computes
`boolMatListProd` on copy `t : Fin (kasD Ecap + 1)`. -/
theorem kasImmStage_eval_bank0 {Ecap : ℕ} (y : Fin (kasWidth Ecap) → Bool)
    (w : ℕ) (hw : w < kasWimm Ecap) :
    (kasImmStage Ecap).eval y ⟨w, lt_of_lt_of_le hw (kasWimm_le_kasWidth Ecap)⟩ =
      y ⟨w, lt_of_lt_of_le hw (kasWimm_le_kasWidth Ecap)⟩ := by
  dsimp only [kasImmStage_eq]
  rw [LayeredBlock.eval_shift]
  simp only [hw, ↓reduceDIte]

theorem kasImmStage_eval_copy {Ecap : ℕ} (hEcap : 0 < Ecap)
    (y : Fin (kasWidth Ecap) → Bool) (t : Fin (kasD Ecap + 1))
    (M : Fin (2 ^ kasL Ecap) → Fin (kasD Ecap) → Fin (kasD Ecap) → Bool)
    (hM : EncodesBoolBank M fun i : Fin (kasWimm Ecap) =>
      y ⟨kasWimm Ecap + (t.val * kasWimm Ecap + i.val), by
      have h1 := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) t.isLt i.isLt
      unfold kasWidth; omega⟩)
    (i j : Fin (kasD Ecap)) :
    (kasImmStage Ecap).eval y
      ⟨kasWimm Ecap + t.val * kasWimm Ecap + i.val * kasD Ecap + j.val, by
        have hbw : boolMatWire (kasD Ecap) 0 i.val j.val < kasWimm Ecap :=
          boolMatWire_lt (Nat.pow_pos (by omega)) i.isLt j.isLt
        have h1 := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) t.isLt hbw
        dsimp only [kasWidth_eq]; simp only [boolMatWire_eq, zero_mul, zero_add] at h1; omega⟩ =
      boolMatListProd (List.ofFn M) i j := by
  have hD : 0 < kasD Ecap := by dsimp only [kasD_eq]; omega
  have hbw : boolMatWire (kasD Ecap) 0 i.val j.val < kasWimm Ecap :=
    boolMatWire_lt (Nat.pow_pos (by omega)) i.isLt j.isLt
  have hbw_eq : boolMatWire (kasD Ecap) 0 i.val j.val = i.val * kasD Ecap + j.val := by
    dsimp only [boolMatWire_eq]; simp
  have hge : ¬ kasWimm Ecap + t.val * kasWimm Ecap + i.val * kasD Ecap + j.val < kasWimm Ecap := by
    omega
  have hsub : kasWimm Ecap + t.val * kasWimm Ecap + i.val * kasD Ecap + j.val - kasWimm Ecap =
      t.val * kasWimm Ecap + boolMatWire (kasD Ecap) 0 i.val j.val := by rw [hbw_eq]; omega
  dsimp only [kasImmStage_eq]
  rw [LayeredBlock.eval_shift]
  simp only [hge, ↓reduceDIte]
  have hidx_eq : (⟨kasWimm Ecap + t.val * kasWimm Ecap + i.val * kasD Ecap + j.val - kasWimm Ecap,
      by have := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) t.isLt hbw; omega⟩ :
      Fin ((kasD Ecap + 1) * kasWimm Ecap)) =
      ⟨t.val * kasWimm Ecap + boolMatWire (kasD Ecap) 0 i.val j.val,
        LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) t.isLt hbw⟩ := Fin.ext hsub
  rw [hidx_eq]
  have hev := LayeredBlock.eval_parRep (W := kasWimm Ecap)
    (B := fun _ : Fin (kasD Ecap + 1) => boolImmBlock (kasD Ecap) (kasL Ecap))
    (fun _ => boolImmBlock_depth (kasD Ecap) (kasL Ecap)) (kasD Ecap + 2)
    (fun _ => boolImmBlock_fanInBound (kasD Ecap) (kasL Ecap))
    (fun r => y ⟨kasWimm Ecap + r.val, by dsimp only [kasWidth_eq]; omega⟩)
    t ⟨boolMatWire (kasD Ecap) 0 i.val j.val, hbw⟩
  refine hev.trans ?_
  simpa only [kasWimm_eq, Fin.val_mk] using boolImmBlock_eval_prod hD M
    (fun r => y ⟨kasWimm Ecap + (t.val * kasWimm Ecap + r.val), by
      have h1 := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) t.isLt r.isLt
      dsimp only [kasWidth_eq]; omega⟩)
    hM i j

/-- Phase 1 (`kasS1` → `kasImmStage` → `kasS3a` → `kasS3b`): computes `faceOf[d, f]` in Slot A
and preserves `present[e]` in Slot B. -/
theorem kas_phase1_eval {m Ecap : ℕ} (hEcap : 0 < Ecap) (P : SimplePlanarGraph m)
    (hE : P.graph.edges.length ≤ Ecap) (x : Fin (kasWidth Ecap) → Bool)
    (hx : EncodesPlanarFaceNext P hE x) :
    let y1 := (kasS1Block Ecap).eval x
    let y2 := (kasImmStage Ecap).eval y1
    let y3a := (kasS3aBlock Ecap).eval y2
    let y3b := (kasS3bBlock Ecap).eval y3a
    (∀ d f : Fin (kasD Ecap), ∀ hlt : d.val * kasD Ecap + f.val < kasWidth Ecap,
      y3b ⟨d.val * kasD Ecap + f.val, hlt⟩ =
        decide (∃ hd : d.val < 2 * P.graph.edges.length, P.rot.faceId (dartOfIdx hd) = f.val)) ∧
    (∀ e : Fin Ecap, ∀ hlt : kasOffPres Ecap + e.val < kasWidth Ecap,
      y3b ⟨kasOffPres Ecap + e.val, hlt⟩ = decide (e.val < P.graph.edges.length)) := by
  classical
  intro y1 y2 y3a y3b
  have hne0 : Ecap ≠ 0 := by omega
  have hD : 0 < kasD Ecap := by dsimp only [kasD_eq]; omega
  have hW : 0 < kasWimm Ecap := kasWimm_pos Ecap
  have hCE : kasCarryEnd Ecap < kasWimm Ecap := kasCarryEnd_lt_kasWimm Ecap
  have hcube : 2 * (kasD Ecap + 1) ^ 3 < kasWimm Ecap := two_mul_cube_lt_kasWimm Ecap
  have hD2_lt_W : 2 * (kasD Ecap * kasD Ecap) < kasWimm Ecap := by
    have h3 : (kasD Ecap + 1) ^ 3 = (kasD Ecap + 1) * (kasD Ecap + 1) * (kasD Ecap + 1) := by ring
    nlinarith only [hcube, h3]
  -- Stage 1: `y1` keeps `present` and sets bank 1 to `boolPowBank (kasFaceNextMat P) L D`.
  have hy1_pres : ∀ e : Fin Ecap,
      y1 ⟨kasOffPres Ecap + e.val, by
        dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffPres_eq]
        have := kasWimm_le_kasWidth Ecap; omega⟩ =
        decide (e.val < P.graph.edges.length) := by
    intro e
    dsimp only [y1, kasS1Block_eq]; rw [LayeredBlock.eval_routeLayer]
    dsimp only [kasS1Src_eq]
    have h1 : kasOffPres Ecap ≤ kasOffPres Ecap + e.val ∧
        kasOffPres Ecap + e.val < kasOffEven Ecap := by
      dsimp only [kasOffPres_eq, kasOffEven_eq]; omega
    simp only [hne0, h1, and_self, ↓reduceIte]
    have hlt : kasOffPres Ecap + e.val < kasWidth Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffPres_eq]
      have := kasWimm_le_kasWidth Ecap; omega
    rw [dite_eq_left hlt]; exact hx.2 e hlt
  have hy1_bank :
      EncodesBoolBank (boolPowBank (kasFaceNextMat (Ecap := Ecap) P) (kasL Ecap) (kasD Ecap))
      fun i : Fin (kasWimm Ecap) => y1 ⟨kasWimm Ecap + (0 * kasWimm Ecap + i.val), by
        have := two_mul_kasWimm_le_kasWidth Ecap; have := i.isLt; omega⟩ := by
    intro q d d' hbw
    dsimp only [y1, kasS1Block_eq]; rw [LayeredBlock.eval_routeLayer]
    have hbw_lt : boolMatWire (kasD Ecap) q.val d.val d'.val <
        2 ^ kasL Ecap * kasD Ecap * kasD Ecap := by
      dsimp only [boolMatWire_eq]
      have h1 : q.val * kasD Ecap + d.val < 2 ^ kasL Ecap * kasD Ecap := by
        nlinarith only [q.isLt, d.isLt]
      nlinarith only [h1, d'.isLt]
    obtain ⟨hq_d, hd_d, hd'_d⟩ := boolMatWire_decode (q := q.val) d.isLt d'.isLt
    have hnotP : ¬ (kasOffPres Ecap ≤ kasWimm Ecap + boolMatWire (kasD Ecap) q.val d.val d'.val ∧
        kasWimm Ecap + boolMatWire (kasD Ecap) q.val d.val d'.val < kasOffEven Ecap) := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffEven_eq]; omega
    have hrg : kasWimm Ecap ≤ kasWimm Ecap + boolMatWire (kasD Ecap) q.val d.val d'.val ∧
        kasWimm Ecap + boolMatWire (kasD Ecap) q.val d.val d'.val <
        kasWimm Ecap + 2 ^ kasL Ecap * kasD Ecap * kasD Ecap := by omega
    dsimp only [kasS1Src_eq, kasS1Const_eq]
    simp only [and_self, zero_mul, zero_add, hne0, hnotP, hrg, Nat.add_sub_cancel_left, ↓reduceIte,
      hd'_d, hd_d, hq_d]
    dsimp only [boolPowBank_apply]
    by_cases hqD : q.val < kasD Ecap
    · by_cases hdd : d.val = d'.val
      · have hfin : d = d' := Fin.ext hdd
        simp [hqD, hfin, boolReflMat_apply]
      · have hfin : d ≠ d' := fun h => hdd (congrArg Fin.val h)
        have hlt_src : d.val * kasD Ecap + d'.val < kasWidth Ecap := by
          have h1 : d.val * kasD Ecap + d'.val < kasD Ecap * kasD Ecap := by
            nlinarith only [d.isLt, d'.isLt]
          have := kasWimm_le_kasWidth Ecap; omega
        simp only [ne_eq, hqD, hdd, hfin, not_false_eq_true, and_self, ↓reduceIte,
          boolReflMat_apply, decide_false, Bool.false_or]
        rw [dite_eq_left hlt_src]
        exact hx.1 d d' hlt_src
    · have hnot : ¬ (q.val < kasD Ecap ∧ d.val ≠ d'.val) := fun h => hqD h.1
      simp only [hqD, ↓reduceIte, boolMatOne_apply]
      exact decide_eq_decide.mpr ⟨Fin.ext, congrArg Fin.val⟩
  -- Stage 2 (`kasImmStage`): preserves `present`, computes `sameFace[d, d']`.
  have hy2_pres : ∀ e : Fin Ecap,
      y2 ⟨kasOffPres Ecap + e.val, by
        dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffPres_eq]
        have := kasWimm_le_kasWidth Ecap; omega⟩ =
        decide (e.val < P.graph.edges.length) := fun e => by
    have hltW : kasOffPres Ecap + e.val < kasWimm Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffPres_eq]; omega
    exact (kasImmStage_eval_bank0 y1 _ hltW).trans (hy1_pres e)
  have hy2_sf : ∀ d d' : Fin (kasD Ecap),
      y2 ⟨kasWimm Ecap + d.val * kasD Ecap + d'.val, by
        have h1 : d.val * kasD Ecap + d'.val < kasD Ecap * kasD Ecap := by
          nlinarith only [d.isLt, d'.isLt]
        have := two_mul_kasWimm_le_kasWidth Ecap; omega⟩ =
        decide (Relation.ReflTransGen (fun a b => kasFaceNextMat P a b = true) d d') := by
    intro d d'
    have himm := kasImmStage_eval_copy hEcap y1 ⟨0, Nat.succ_pos _⟩ _ hy1_bank d d'
    simp only [zero_mul, add_zero] at himm
    dsimp only [y2]; rw [himm]
    exact Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq, boolMatListProd_powBank_eq_true_iff _ (kasD_lt_two_pow_kasL Ecap).le,
        exists_boolStepPath_iff_reflTransGen _ le_rfl])
  -- Stage 3a: preserves `present` & `sameFace`, computes `noSmallerFace[d, f]`.
  have hy3a_pres : ∀ e : Fin Ecap,
      y3a ⟨kasOffPres Ecap + e.val, by
        dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffPres_eq]
        have := kasWimm_le_kasWidth Ecap; omega⟩ =
        decide (e.val < P.graph.edges.length) := fun e => by
    have hltW : kasOffPres Ecap + e.val < kasWimm Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffPres_eq]; omega
    have hrg : (kasOffPres Ecap ≤ kasOffPres Ecap + e.val ∧
        kasOffPres Ecap + e.val < kasOffEven Ecap) ∨
        (kasWimm Ecap ≤ kasOffPres Ecap + e.val ∧
          kasOffPres Ecap + e.val < kasWimm Ecap + kasD Ecap * kasD Ecap) :=
      Or.inl ⟨Nat.le_add_right _ _, by dsimp only [kasOffPres_eq, kasOffEven_eq]; omega⟩
    have hnotN : ¬ (kasWimm Ecap + kasD Ecap * kasD Ecap ≤ kasOffPres Ecap + e.val ∧
        kasOffPres Ecap + e.val < kasWimm Ecap + 2 * (kasD Ecap * kasD Ecap)) := by omega
    dsimp only [y3a, kasS3aBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS3aWW_eq, kasS3aNeg_eq]
    simp only [hne0, hrg, hnotN, ↓reduceIte, decide_false, Bool.false_xor]
    rw [sum_single_fin y2 _ (lt_of_lt_of_le hltW (kasWimm_le_kasWidth Ecap)), hy2_pres e,
      bool_one_le_toNat]
  have hy3a_sf : ∀ d f : Fin (kasD Ecap),
      y3a ⟨kasWimm Ecap + d.val * kasD Ecap + f.val, by
        have h1 : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
          nlinarith only [d.isLt, f.isLt]
        have := two_mul_kasWimm_le_kasWidth Ecap; omega⟩ =
        decide (Relation.ReflTransGen (fun a b => kasFaceNextMat P a b = true) d f) := fun d f => by
    have h1 : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
      nlinarith only [d.isLt, f.isLt]
    have hrg : (kasOffPres Ecap ≤ kasWimm Ecap + d.val * kasD Ecap + f.val ∧
        kasWimm Ecap + d.val * kasD Ecap + f.val < kasOffEven Ecap) ∨
        (kasWimm Ecap ≤ kasWimm Ecap + d.val * kasD Ecap + f.val ∧
          kasWimm Ecap + d.val * kasD Ecap + f.val < kasWimm Ecap + kasD Ecap * kasD Ecap) :=
      Or.inr ⟨by omega, by omega⟩
    have hnotN : ¬ (kasWimm Ecap + kasD Ecap * kasD Ecap ≤
        kasWimm Ecap + d.val * kasD Ecap + f.val ∧
        kasWimm Ecap + d.val * kasD Ecap + f.val < kasWimm Ecap + 2 * (kasD Ecap * kasD Ecap)) := by
      omega
    dsimp only [y3a, kasS3aBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS3aWW_eq, kasS3aNeg_eq]
    simp only [hne0, hrg, hnotN, ↓reduceIte, decide_false, Bool.false_xor]
    rw [sum_single_fin y2 _ (by have := two_mul_kasWimm_le_kasWidth Ecap; omega), hy2_sf d f,
      bool_one_le_toNat]
  have hy3a_nsf : ∀ d f : Fin (kasD Ecap),
      y3a ⟨kasWimm Ecap + kasD Ecap * kasD Ecap + d.val * kasD Ecap + f.val, by
        have h1 : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
          nlinarith only [d.isLt, f.isLt]
        have := two_mul_kasWimm_le_kasWidth Ecap; omega⟩ =
        decide (∀ f' : Fin (kasD Ecap), f'.val < f.val →
          ¬ Relation.ReflTransGen (fun a b => kasFaceNextMat P a b = true) d f') := fun d f => by
    have h1 : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
      nlinarith only [d.isLt, f.isLt]
    have hnot1 : ¬ ((kasOffPres Ecap ≤ kasWimm Ecap + kasD Ecap * kasD Ecap +
          d.val * kasD Ecap + f.val ∧
        kasWimm Ecap + kasD Ecap * kasD Ecap + d.val * kasD Ecap + f.val < kasOffEven Ecap) ∨
        (kasWimm Ecap ≤ kasWimm Ecap + kasD Ecap * kasD Ecap + d.val * kasD Ecap + f.val ∧
        kasWimm Ecap + kasD Ecap * kasD Ecap + d.val * kasD Ecap + f.val <
          kasWimm Ecap + kasD Ecap * kasD Ecap)) := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffEven_eq]; omega
    have hrg2 : kasWimm Ecap + kasD Ecap * kasD Ecap ≤
        kasWimm Ecap + kasD Ecap * kasD Ecap + d.val * kasD Ecap + f.val ∧
        kasWimm Ecap + kasD Ecap * kasD Ecap + d.val * kasD Ecap + f.val <
        kasWimm Ecap + 2 * (kasD Ecap * kasD Ecap) := by omega
    have hsub : kasWimm Ecap + kasD Ecap * kasD Ecap + d.val * kasD Ecap + f.val -
        (kasWimm Ecap + kasD Ecap * kasD Ecap) = d.val * kasD Ecap + f.val := by omega
    have hdiv : (d.val * kasD Ecap + f.val) / kasD Ecap = d.val := mul_add_div_right hD f.isLt
    have hmod : (d.val * kasD Ecap + f.val) % kasD Ecap = f.val := mul_add_mod_right f.isLt
    dsimp only [y3a, kasS3aBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS3aWW_eq, kasS3aNeg_eq]
    simp only [and_self, hne0, hnot1, hrg2, ↓reduceIte, hsub, hdiv, hmod, decide_true,
      Bool.true_xor]
    rw [Bool.not_eq_eq_eq_not, kas_not_decide]
    apply decide_eq_decide.mpr
    constructor
    · intro hge hall
      have hpos : 0 < ∑ src : Fin (kasWidth Ecap),
          (if kasWimm Ecap + d.val * kasD Ecap ≤ src.val ∧
              src.val < kasWimm Ecap + d.val * kasD Ecap + f.val then 1 else 0) *
            (y2 src).toNat := by omega
      obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have hc : kasWimm Ecap + d.val * kasD Ecap ≤ src.val ∧
          src.val < kasWimm Ecap + d.val * kasD Ecap + f.val := by
        by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
      have hy2t : y2 src = true := by
        by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
      let f' : Fin (kasD Ecap) := ⟨src.val - (kasWimm Ecap + d.val * kasD Ecap), by omega⟩
      have hsrc : src = ⟨kasWimm Ecap + d.val * kasD Ecap + f'.val, by
          have : d.val * kasD Ecap + f'.val < kasD Ecap * kasD Ecap := by
            nlinarith only [d.isLt, f'.isLt]
          have := two_mul_kasWimm_le_kasWidth Ecap; omega⟩ := Fin.ext (by dsimp [f']; omega)
      rw [hsrc, hy2_sf d f', decide_eq_true_eq] at hy2t
      exact hall f' (by dsimp [f']; omega) hy2t
    · intro hnot; push Not at hnot
      obtain ⟨f', hf'_lt, hrt⟩ := hnot
      let w : Fin (kasWidth Ecap) := ⟨kasWimm Ecap + d.val * kasD Ecap + f'.val, by
        have : d.val * kasD Ecap + f'.val < kasD Ecap * kasD Ecap := by
          nlinarith only [d.isLt, f'.isLt]
        have := two_mul_kasWimm_le_kasWidth Ecap; omega⟩
      have hterm : 1 ≤ (if kasWimm Ecap + d.val * kasD Ecap ≤ w.val ∧
          w.val < kasWimm Ecap + d.val * kasD Ecap + f.val then 1 else 0) * (y2 w).toNat := by
        have hc : kasWimm Ecap + d.val * kasD Ecap ≤ w.val ∧
            w.val < kasWimm Ecap + d.val * kasD Ecap + f.val := by dsimp [w]; omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
        dsimp only [w]; rw [hy2_sf d f', decide_eq_true hrt]; decide
      exact one_le_sum_of_mem w hterm
  -- Stage 3b: computes `faceOf[d, f]` in Slot A and preserves `present[e]` in Slot B.
  refine ⟨fun d f hlt => ?_, fun e hlt => ?_⟩
  · have h1 : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
      nlinarith only [d.isLt, f.isLt]
    have hdiv : (d.val * kasD Ecap + f.val) / kasD Ecap = d.val := mul_add_div_right hD f.isLt
    have hmod : (d.val * kasD Ecap + f.val) % kasD Ecap = f.val := mul_add_mod_right f.isLt
    dsimp only [y3b, kasS3bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS3bWW_eq, kasS3bTh_eq]
    simp only [hne0, h1, ↓reduceIte, Bool.false_xor, hdiv, hmod]
    have hsp : ∀ src : Fin (kasWidth Ecap),
        (((if src.val = kasOffPres Ecap + d.val / 2 then 1 else 0) +
          (if src.val = kasWimm Ecap + d.val * kasD Ecap + f.val then 1 else 0)) +
          (if src.val = kasWimm Ecap + kasD Ecap * kasD Ecap + d.val * kasD Ecap + f.val
            then 1 else 0)) * (y3a src).toNat =
        (if src.val = kasOffPres Ecap + d.val / 2 then 1 else 0) * (y3a src).toNat +
        (if src.val = kasWimm Ecap + d.val * kasD Ecap + f.val then 1 else 0) * (y3a src).toNat +
        (if src.val = kasWimm Ecap + kasD Ecap * kasD Ecap + d.val * kasD Ecap + f.val
          then 1 else 0) * (y3a src).toNat := fun _ => by ring
    simp_rw [hsp]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have he_lt : d.val / 2 < Ecap := by have := d.isLt; dsimp only [kasD_eq] at this; omega
    have hw1 : kasOffPres Ecap + d.val / 2 < kasWidth Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffPres_eq]
      have := kasWimm_le_kasWidth Ecap; omega
    have hw2 : kasWimm Ecap + d.val * kasD Ecap + f.val < kasWidth Ecap := by
      have := two_mul_kasWimm_le_kasWidth Ecap; omega
    have hw3 : kasWimm Ecap + kasD Ecap * kasD Ecap + d.val * kasD Ecap +
      f.val < kasWidth Ecap := by
      have := two_mul_kasWimm_le_kasWidth Ecap; omega
    rw [sum_single_fin y3a _ hw1, sum_single_fin y3a _ hw2, sum_single_fin y3a _ hw3,
      hy3a_pres ⟨d.val / 2, he_lt⟩, hy3a_sf d f, hy3a_nsf d f]
    apply decide_eq_decide.mpr
    rw [← kas_faceOf_iff P hE d f]
    have h3 : ∀ (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R],
        (3 ≤ (decide P).toNat + (decide Q).toNat + (decide R).toNat ↔ P ∧ Q ∧ R) := by
      intro P Q R _ _ _
      by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]
    have hc_iff : (∀ f' : Fin (kasD Ecap), f'.val < f.val →
        ¬ Relation.ReflTransGen (fun a b => kasFaceNextMat P a b = true) d f') ↔
        (∀ f' : Fin (kasD Ecap), f' < f →
          ¬ Relation.ReflTransGen (fun a b => kasFaceNextMat P a b = true) d f') :=
      forall_congr' fun _ => imp_congr_left Fin.lt_def.symm
    exact (h3 _ _ _).trans (and_congr_right fun _ => and_congr_right fun _ => hc_iff)
  · have hnot1 : ¬ kasOffPres Ecap + e.val < kasD Ecap * kasD Ecap := by
      dsimp only [kasOffPres_eq]; omega
    have hrg2 : kasOffPres Ecap ≤ kasOffPres Ecap + e.val ∧
        kasOffPres Ecap + e.val < kasOffEven Ecap := by
          dsimp only [kasOffPres_eq, kasOffEven_eq]; omega
    dsimp only [y3b, kasS3bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS3bWW_eq, kasS3bTh_eq]
    simp only [and_self, hne0, hnot1, hrg2, ↓reduceIte, Bool.false_xor]
    rw [sum_single_fin y3a _ hlt, hy3a_pres e, bool_one_le_toNat]

/-- Phase 2 (`kasS4a` → `kasS4b` → `kasS4c` → `kasImmStage`): preserves `faceOf` (Slot A) and
`present` (Slot B), writes `faceEvenBase[f]` in Slot C, and computes `reachLe[t, f, g]` for all
`t : Fin (kasD Ecap + 1)` in banks `1 .. D + 1`. -/
theorem kas_phase2_eval {m Ecap : ℕ} (hEcap : 0 < Ecap) (P : SimplePlanarGraph m)
    (hE : P.graph.edges.length ≤ Ecap) (y : Fin (kasWidth Ecap) → Bool)
    (hface : ∀ d f : Fin (kasD Ecap), ∀ hlt : d.val * kasD Ecap + f.val < kasWidth Ecap,
      y ⟨d.val * kasD Ecap + f.val, hlt⟩ =
        decide (∃ hd : d.val < 2 * P.graph.edges.length, P.rot.faceId (dartOfIdx hd) = f.val))
    (hpres : ∀ e : Fin Ecap, ∀ hlt : kasOffPres Ecap + e.val < kasWidth Ecap,
      y ⟨kasOffPres Ecap + e.val, hlt⟩ = decide (e.val < P.graph.edges.length)) :
    let y4a := (kasS4aBlock Ecap).eval y
    let y4b := (kasS4bBlock Ecap).eval y4a
    let y4c := (kasS4cBlock Ecap).eval y4b
    let y5 := (kasImmStage Ecap).eval y4c
    (∀ d f : Fin (kasD Ecap), ∀ hlt : d.val * kasD Ecap + f.val < kasWidth Ecap,
      y5 ⟨d.val * kasD Ecap + f.val, hlt⟩ =
        decide (∃ hd : d.val < 2 * P.graph.edges.length, P.rot.faceId (dartOfIdx hd) = f.val)) ∧
    (∀ e : Fin Ecap, ∀ hlt : kasOffPres Ecap + e.val < kasWidth Ecap,
      y5 ⟨kasOffPres Ecap + e.val, hlt⟩ = decide (e.val < P.graph.edges.length)) ∧
    (∀ f : Fin (kasD Ecap), ∀ hlt : kasOffEven Ecap + f.val < kasWidth Ecap,
      y5 ⟨kasOffEven Ecap + f.val, hlt⟩ =
        @decide (∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
          !(faceOrientParity P.rot (fun _ => false) f') = true) (Classical.propDecidable _)) ∧
    (∀ (t : Fin (kasD Ecap + 1)) (f g : Fin (kasD Ecap)),
      y5 ⟨kasWimm Ecap + t.val * kasWimm Ecap + f.val * kasD Ecap + g.val, by
        have hbw : boolMatWire (kasD Ecap) 0 f.val g.val < kasWimm Ecap :=
          boolMatWire_lt (Nat.pow_pos (by omega)) f.isLt g.isLt
        have h1 := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) t.isLt hbw
        dsimp only [kasWidth_eq]; simp only [boolMatWire_eq, zero_mul, zero_add] at h1; omega⟩ =
        boolMatListProd (List.ofFn (boolPowBank (kasDualAdjMat P) (kasL Ecap) t.val)) f g) := by
  classical
  classical
  intro y4a y4b y4c y5
  have hne0 : Ecap ≠ 0 := by omega
  have hD : 0 < kasD Ecap := by dsimp only [kasD_eq]; omega
  have hW : 0 < kasWimm Ecap := kasWimm_pos Ecap
  have hCE : kasCarryEnd Ecap < kasWimm Ecap := kasCarryEnd_lt_kasWimm Ecap
  have hcube : 2 * (kasD Ecap + 1) ^ 3 < kasWimm Ecap := two_mul_cube_lt_kasWimm Ecap
  have hW2 : 2 * kasWimm Ecap ≤ kasWidth Ecap := two_mul_kasWimm_le_kasWidth Ecap
  have hW1 : kasWimm Ecap ≤ kasWidth Ecap := kasWimm_le_kasWidth Ecap
  have hfit4a : kasS4aOffBr Ecap + kasD Ecap * kasD Ecap * kasD Ecap < 2 * kasWimm Ecap := by
    dsimp only [kasS4aOffBr_eq]
    have h3 : (kasD Ecap + 1) ^ 3 = (kasD Ecap + 1) * (kasD Ecap + 1) * (kasD Ecap + 1) := by ring
    nlinarith only [hcube, h3]
  have hfit4b : kasS4bOffAdj Ecap + kasD Ecap * kasD Ecap < 2 * kasWimm Ecap := by
    dsimp only [kasS4bOffAdj_eq]
    have h3 : (kasD Ecap + 1) ^ 3 = (kasD Ecap + 1) * (kasD Ecap + 1) * (kasD Ecap + 1) := by ring
    nlinarith only [hcube, h3]
  -- Carry-through helper for wires `< kasOffEven Ecap` across 4a, 4b, 4c, 5.
  have hcarry : ∀ w : ℕ, (hw : w < kasOffEven Ecap) →
      y4a ⟨w, by
        dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE
        dsimp only [kasOffEven_eq] at hw; omega⟩ =
        y ⟨w, by
          dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE
          dsimp only [kasOffEven_eq] at hw; omega⟩ ∧
      y4b ⟨w, by
        dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE
        dsimp only [kasOffEven_eq] at hw; omega⟩ =
        y ⟨w, by
          dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE
          dsimp only [kasOffEven_eq] at hw; omega⟩ ∧
      y4c ⟨w, by
        dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE
        dsimp only [kasOffEven_eq] at hw; omega⟩ =
        y ⟨w, by
          dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE
          dsimp only [kasOffEven_eq] at hw; omega⟩ := by
    intro w hw
    have hw_ltW : w < kasWimm Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffEven_eq] at hw; omega
    have hw_lt : w < kasWidth Ecap := lt_of_lt_of_le hw_ltW hW1
    have h4a : y4a ⟨w, hw_lt⟩ = y ⟨w, hw_lt⟩ := by
      have hnotC : ¬ (kasS4aOffCnt Ecap ≤ w ∧ w < kasS4aOffBr Ecap) := by
        dsimp only [kasS4aOffCnt_eq]; omega
      have hnotB : ¬ (kasS4aOffBr Ecap ≤ w ∧
        w < kasS4aOffBr Ecap + kasD Ecap * kasD Ecap * kasD Ecap) := by
        dsimp only [kasS4aOffBr_eq]; omega
      dsimp only [y4a, kasS4aBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS4aWW_eq, kasS4aTh_eq, kasS4aNeg_eq]
      simp only [hne0, hw, hnotC, hnotB, ↓reduceIte, Bool.false_xor]
      rw [sum_single_fin y w hw_lt, bool_one_le_toNat]
    have h4b : y4b ⟨w, hw_lt⟩ = y ⟨w, hw_lt⟩ := by
      have hnot1 : ¬ (kasWimm Ecap ≤ w ∧ w < kasS4bOffAdj Ecap) := by omega
      dsimp only [y4b, kasS4bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS4bWW_eq, kasS4bTh_eq]
      simp only [hne0, hw, hnot1, ↓reduceIte, Bool.false_xor]
      rw [sum_single_fin y4a w hw_lt, h4a, bool_one_le_toNat]
    have h4c : y4c ⟨w, hw_lt⟩ = y ⟨w, hw_lt⟩ := by
      have hnotW : ¬ kasWimm Ecap ≤ w := by omega
      dsimp only [y4c, kasS4cBlock_eq]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [kasS4cWW_eq, kasS4cTh_eq]
      simp only [hne0, hw, hnotW, ↓reduceIte, Bool.false_xor]
      rw [sum_single_fin y4b w hw_lt, h4b, bool_one_le_toNat]
    exact ⟨h4a, h4b, h4c⟩
  -- Define `oddCnt f = #{d : Dart P.graph | faceId d = f ∧ d.index % 2 = 1}`
  let oddCnt (f : Fin (kasD Ecap)) : ℕ :=
    (Finset.univ.filter fun d : Dart P.graph => P.rot.faceId d = f.val ∧ d.index % 2 = 1).card
  have hoddCnt_le : ∀ f : Fin (kasD Ecap), oddCnt f ≤ kasD Ecap := fun f => by
    calc oddCnt f ≤ Fintype.card (Dart P.graph) := Finset.card_le_univ _
      _ = 2 * P.graph.edges.length := by
          rw [Fintype.card_congr (Dart.indexEquiv P.graph), Fintype.card_fin]
      _ ≤ kasD Ecap := by dsimp only [kasD_eq]; omega
  -- Stage 4a outputs: `isFaceId`, `cntCmp`, `dartBridge`.
  have hDltW : kasD Ecap < kasWimm Ecap := by
    have h3 : (kasD Ecap + 1) ^ 3 = (kasD Ecap + 1) * (kasD Ecap + 1) * (kasD Ecap + 1) := by ring
    nlinarith only [hcube, h3]
  have hy4a_isFace : ∀ f : Fin (kasD Ecap),
      y4a ⟨kasWimm Ecap + f.val, by have := f.isLt; omega⟩ =
        decide (∃ f' : P.rot.Face, faceIdOf P f' = f.val) := by
    intro f
    have hnotE : ¬ kasWimm Ecap + f.val < kasOffEven Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffEven_eq]; omega
    have hrg : kasWimm Ecap ≤ kasWimm Ecap + f.val ∧
        kasWimm Ecap + f.val < kasWimm Ecap + kasD Ecap := by omega
    have hnotC : ¬ (kasS4aOffCnt Ecap ≤ kasWimm Ecap + f.val ∧
        kasWimm Ecap + f.val < kasS4aOffBr Ecap) := by dsimp only [kasS4aOffCnt_eq]; omega
    have hnotB : ¬ (kasS4aOffBr Ecap ≤ kasWimm Ecap + f.val ∧
        kasWimm Ecap + f.val < kasS4aOffBr Ecap + kasD Ecap * kasD Ecap * kasD Ecap) := by
      dsimp only [kasS4aOffBr_eq]; omega
    dsimp only [y4a, kasS4aBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS4aWW_eq, kasS4aTh_eq, kasS4aNeg_eq]
    simp only [and_self, hne0, hnotE, hrg, hnotC, hnotB, Nat.add_sub_cancel_left, ↓reduceIte,
      Bool.false_xor]
    apply decide_eq_decide.mpr
    constructor
    · intro hge
      have hpos : 0 < ∑ src : Fin (kasWidth Ecap),
          (if src.val < kasD Ecap * kasD Ecap ∧ src.val % kasD Ecap = f.val then 1 else 0) *
            (y src).toNat := by omega
      obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have hc : src.val < kasD Ecap * kasD Ecap ∧ src.val % kasD Ecap = f.val := by
        by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
      have hyt : y src = true := by
        by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
      let d : Fin (kasD Ecap) := ⟨src.val / kasD Ecap, Nat.div_lt_of_lt_mul hc.1⟩
      have hlt_s : d.val * kasD Ecap + f.val < kasWidth Ecap := by
        have := Nat.div_add_mod src.val (kasD Ecap); dsimp [d]; rw [hc.2, mul_comm] at this; omega
      have hsrc : src = ⟨d.val * kasD Ecap + f.val, hlt_s⟩ := by
        apply Fin.ext; dsimp [d]; have := Nat.div_add_mod src.val (kasD Ecap)
        rw [hc.2, mul_comm] at this; exact this.symm
      rw [hsrc, hface d f hlt_s, decide_eq_true_eq] at hyt
      obtain ⟨hd, hfid⟩ := hyt
      exact ⟨Quotient.mk _ (dartOfIdx hd), (faceIdOf_mk P _).trans hfid⟩
    · rintro ⟨f', hf'⟩
      induction f' using Quotient.inductionOn with | _ d =>
        rw [faceIdOf_mk] at hf'
        have hd_lt : d.index < kasD Ecap :=
          lt_of_lt_of_le (dart_index_lt d) (by dsimp only [kasD_eq]; omega)
        let w : Fin (kasWidth Ecap) := ⟨d.index * kasD Ecap + f.val, by
          have : d.index * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
            nlinarith only [hd_lt, f.isLt]
          dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; omega⟩
        have hterm : 1 ≤ (if w.val < kasD Ecap * kasD Ecap ∧ w.val % kasD Ecap = f.val
            then 1 else 0) * (y w).toNat := by
          have hc : w.val < kasD Ecap * kasD Ecap ∧ w.val % kasD Ecap = f.val :=
            ⟨by dsimp [w]; nlinarith only [hd_lt, f.isLt], mul_add_mod_right f.isLt⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
          dsimp only [w]; rw [hface ⟨d.index, hd_lt⟩ f w.isLt]
          have hex : ∃ hd : d.index < 2 * P.graph.edges.length,
              P.rot.faceId (dartOfIdx hd) = f.val :=
                ⟨(dart_index_lt d), by rw [dartOfIdx_eq_of_index, hf']⟩
          rw [decide_eq_true hex]; decide
        exact one_le_sum_of_mem w hterm
  have hy4a_cnt : ∀ (f : Fin (kasD Ecap)) (c : Fin (kasD Ecap + 1)) (side : Fin 2),
      y4a ⟨kasS4aOffCnt Ecap + ((f.val * (kasD Ecap + 1) + c.val) * 2 + side.val), by
        have h1 : f.val * (kasD Ecap + 1) + c.val < kasD Ecap * (kasD Ecap + 1) := by
          nlinarith only [f.isLt, c.isLt]
        have h2 : (f.val * (kasD Ecap + 1) + c.val) * 2 + side.val <
            kasD Ecap * (kasD Ecap + 1) * 2 := by nlinarith only [h1, side.isLt]
        dsimp only [kasS4aOffCnt_eq]; dsimp only [kasS4aOffBr_eq] at hfit4a; omega⟩ =
        if side.val = 0 then decide (c.val ≤ oddCnt f) else decide (oddCnt f ≤ c.val) := by
    intro f c side
    have h1 : f.val * (kasD Ecap + 1) + c.val < kasD Ecap * (kasD Ecap + 1) := by
      nlinarith only [f.isLt, c.isLt]
    have h2 : (f.val * (kasD Ecap + 1) + c.val) * 2 + side.val <
        kasD Ecap * (kasD Ecap + 1) * 2 := by nlinarith only [h1, side.isLt]
    set rel := (f.val * (kasD Ecap + 1) + c.val) * 2 + side.val
    have hsd : rel % 2 = side.val := mul_add_mod_right side.isLt
    have hd1 : rel / 2 = f.val * (kasD Ecap + 1) + c.val := mul_add_div_right (by omega) side.isLt
    have hcd : rel / 2 % (kasD Ecap + 1) = c.val := by rw [hd1]; exact mul_add_mod_right c.isLt
    have hfd : rel / 2 / (kasD Ecap + 1) = f.val := by
      rw [hd1]; exact mul_add_div_right (Nat.succ_pos _) c.isLt
    have hnotE : ¬ kasS4aOffCnt Ecap + rel < kasOffEven Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasS4aOffCnt_eq,
        kasOffEven_eq]; omega
    have hnotF : ¬ (kasWimm Ecap ≤ kasS4aOffCnt Ecap + rel ∧
        kasS4aOffCnt Ecap + rel < kasWimm Ecap + kasD Ecap) := by
          dsimp only [kasS4aOffCnt_eq]; omega
    have hrgC : kasS4aOffCnt Ecap ≤ kasS4aOffCnt Ecap + rel ∧
        kasS4aOffCnt Ecap + rel < kasS4aOffBr Ecap := by
      dsimp only [kasS4aOffCnt_eq, kasS4aOffBr_eq]; omega
    dsimp only [y4a, kasS4aBlock_eq]
    change (LayeredBlock.oneLayer _ _ _ _ _).eval y ⟨kasS4aOffCnt Ecap + rel, by
      dsimp only [kasS4aOffCnt_eq]; dsimp only [kasS4aOffBr_eq] at hfit4a; omega⟩ = _
    rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS4aWW_eq, kasS4aTh_eq, kasS4aNeg_eq]
    simp only [and_self, hne0, hnotE, hnotF, hrgC, Nat.add_sub_cancel_left, ↓reduceIte, hsd, hcd,
      hfd]
    have hsum : (∑ src : Fin (kasWidth Ecap),
        (if src.val < kasD Ecap * kasD Ecap ∧ src.val % kasD Ecap = f.val ∧
            src.val / kasD Ecap % 2 = 1 then 1 else 0) * (y src).toNat) = oddCnt f := by
      unfold oddCnt
      rw [Finset.card_eq_sum_ones]
      symm
      refine Finset.sum_bij_ne_zero
        (fun d _ _ => ⟨d.index * kasD Ecap + f.val, by
          have hd_lt : d.index < kasD Ecap :=
            lt_of_lt_of_le (dart_index_lt d) (by dsimp only [kasD_eq]; omega)
          have : d.index * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
            nlinarith only [hd_lt, f.isLt]
          dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; omega⟩)
        (fun _ _ _ => Finset.mem_univ _)
        (fun d₁ _ _ d₂ _ _ heq => by
          have hv := congrArg Fin.val heq; dsimp only at hv
          have hdiv := congrArg (· / kasD Ecap) hv
          rw [mul_add_div_right hD f.isLt, mul_add_div_right hD f.isLt] at hdiv
          exact (Dart.indexEquiv P.graph).injective (Fin.ext hdiv))
        (fun src _ hnz => by
          have hc : src.val < kasD Ecap * kasD Ecap ∧ src.val % kasD Ecap = f.val ∧
              src.val / kasD Ecap % 2 = 1 := by
            by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
          have hyt : y src = true := by
            by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
          let d_fin : Fin (kasD Ecap) := ⟨src.val / kasD Ecap, Nat.div_lt_of_lt_mul hc.1⟩
          have hlt_s : d_fin.val * kasD Ecap + f.val < kasWidth Ecap := by
            have := Nat.div_add_mod src.val (kasD Ecap); dsimp [d_fin]; rw [hc.2.1,
              mul_comm] at this; omega
          have hsrc : src = ⟨d_fin.val * kasD Ecap + f.val, hlt_s⟩ := by
            apply Fin.ext; dsimp [d_fin]; have := Nat.div_add_mod src.val (kasD Ecap)
            rw [hc.2.1, mul_comm] at this; exact this.symm
          rw [hsrc, hface d_fin f hlt_s, decide_eq_true_eq] at hyt
          obtain ⟨hd, hfid⟩ := hyt
          refine ⟨dartOfIdx hd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfid, by
            rw [dartOfIdx_index]; exact hc.2.2⟩, by omega, ?_⟩
          apply Fin.ext; dsimp only; rw [dartOfIdx_index]
          exact (congrArg Fin.val hsrc).symm)
        (fun d hd _ => by
          have hmf := (Finset.mem_filter.mp hd).2
          have hd_lt : d.index < kasD Ecap :=
            lt_of_lt_of_le (dart_index_lt d) (by dsimp only [kasD_eq]; omega)
          have h1' : d.index * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
            nlinarith only [hd_lt, f.isLt]
          have h2' : (d.index * kasD Ecap + f.val) % kasD Ecap = f.val := mul_add_mod_right f.isLt
          have h3' : (d.index * kasD Ecap + f.val) / kasD Ecap % 2 = 1 := by
            rw [mul_add_div_right hD f.isLt]; exact hmf.2
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1', h2', h3'⟩), one_mul]
          have hlt_df : d.index * kasD Ecap + f.val < kasWidth Ecap := by
            dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; omega
          rw [hface ⟨d.index, hd_lt⟩ f hlt_df]
          have hex : ∃ hd' : d.index < 2 * P.graph.edges.length,
              P.rot.faceId (dartOfIdx hd') = f.val :=
            ⟨(dart_index_lt d), by rw [dartOfIdx_eq_of_index, hmf.1]⟩
          rw [decide_eq_true hex]; rfl)
    rw [hsum]
    rcases side with ⟨_ | _ | _, hs'⟩
    · simp
    · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, decide_true, Bool.true_xor]
      by_cases hle : oddCnt f ≤ c.val <;>
        simp [hle, show c.val + 1 ≤ oddCnt f ↔ ¬ oddCnt f ≤ c.val by omega]
    · omega
  have hy4a_br : ∀ d f g : Fin (kasD Ecap),
      y4a ⟨kasS4aOffBr Ecap + ((d.val * kasD Ecap + f.val) * kasD Ecap + g.val), by
        have h1 : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
          nlinarith only [d.isLt, f.isLt]
        have h2 : (d.val * kasD Ecap + f.val) * kasD Ecap + g.val <
            kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1, g.isLt]
        omega⟩ =
        decide (∃ hd : d.val < 2 * P.graph.edges.length,
          P.rot.faceId (dartOfIdx hd) = f.val ∧ P.rot.faceId (dartOfIdx hd).reverse = g.val) := by
    intro d f g
    have h1 : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
      nlinarith only [d.isLt, f.isLt]
    have h2 : (d.val * kasD Ecap + f.val) * kasD Ecap + g.val <
        kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1, g.isLt]
    set rel := (d.val * kasD Ecap + f.val) * kasD Ecap + g.val
    have hgd : rel % kasD Ecap = g.val := mul_add_mod_right g.isLt
    have hr1 : rel / kasD Ecap = d.val * kasD Ecap + f.val := mul_add_div_right hD g.isLt
    have hfd : rel / kasD Ecap % kasD Ecap = f.val := by rw [hr1]; exact mul_add_mod_right f.isLt
    have hdd : rel / kasD Ecap / kasD Ecap = d.val := by rw [hr1]; exact mul_add_div_right hD f.isLt
    have hnotE : ¬ kasS4aOffBr Ecap + rel < kasOffEven Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasS4aOffBr_eq,
        kasOffEven_eq]; omega
    have hnotF : ¬ (kasWimm Ecap ≤ kasS4aOffBr Ecap + rel ∧
        kasS4aOffBr Ecap + rel < kasWimm Ecap + kasD Ecap) := by dsimp only [kasS4aOffBr_eq]; omega
    have hnotC : ¬ (kasS4aOffCnt Ecap ≤ kasS4aOffBr Ecap + rel ∧
        kasS4aOffBr Ecap + rel < kasS4aOffBr Ecap) := by omega
    have hrgB : kasS4aOffBr Ecap ≤ kasS4aOffBr Ecap + rel ∧
        kasS4aOffBr Ecap + rel < kasS4aOffBr Ecap + kasD Ecap * kasD Ecap * kasD Ecap := by omega
    dsimp only [y4a, kasS4aBlock_eq]
    change (LayeredBlock.oneLayer _ _ _ _ _).eval y ⟨kasS4aOffBr Ecap + rel, by omega⟩ = _
    rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS4aWW_eq, kasS4aTh_eq, kasS4aNeg_eq]
    simp only [and_self, hne0, hnotE, hnotF, hnotC, hrgB, Nat.add_sub_cancel_left, ↓reduceIte,
      Bool.false_xor,
      hgd, hfd, hdd]
    have hsp : ∀ src : Fin (kasWidth Ecap),
        ((if src.val = d.val * kasD Ecap + f.val then 1 else 0) +
          (if src.val = revDartIdx d.val * kasD Ecap + g.val then 1 else 0)) * (y src).toNat =
        (if src.val = d.val * kasD Ecap + f.val then 1 else 0) * (y src).toNat +
        (if src.val = revDartIdx d.val * kasD Ecap + g.val then 1 else 0) * (y src).toNat :=
      fun _ => by ring
    simp_rw [hsp]; rw [Finset.sum_add_distrib]
    have hrev_lt : revDartIdx d.val < kasD Ecap := revDartIdx_lt d.isLt
    have hw1 : d.val * kasD Ecap + f.val < kasWidth Ecap := by
      have : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := h1
      have : kasD Ecap * kasD Ecap < kasWimm Ecap := by
        dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; omega
      omega
    have hw2 : revDartIdx d.val * kasD Ecap + g.val < kasWidth Ecap := by
      have : revDartIdx d.val * kasD Ecap + g.val < kasD Ecap * kasD Ecap := by
        nlinarith only [hrev_lt, g.isLt]
      have : kasD Ecap * kasD Ecap < kasWimm Ecap := by
        dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; omega
      omega
    rw [sum_single_fin y _ hw1, sum_single_fin y _ hw2, hface d f hw1,
      hface ⟨revDartIdx d.val, hrev_lt⟩ g hw2]
    have hrev_iff : (∃ hd : d.val < 2 * P.graph.edges.length,
          P.rot.faceId (dartOfIdx hd) = f.val) ∧
        (∃ hd' : revDartIdx d.val < 2 * P.graph.edges.length,
          P.rot.faceId (dartOfIdx hd') = g.val) ↔
        ∃ hd : d.val < 2 * P.graph.edges.length,
          P.rot.faceId (dartOfIdx hd) = f.val ∧ P.rot.faceId (dartOfIdx hd).reverse = g.val := by
      constructor
      · rintro ⟨⟨hd, h1'⟩, ⟨hd', h2'⟩⟩
        refine ⟨hd, h1', ?_⟩
        have hreq : (dartOfIdx hd).reverse = dartOfIdx hd' := by
          apply (Dart.indexEquiv P.graph).injective; apply Fin.ext
          change (dartOfIdx hd).reverse.index = (dartOfIdx hd').index
          rw [← revDartIdx_dart_index, dartOfIdx_index, dartOfIdx_index]
        rw [hreq]; exact h2'
      · rintro ⟨hd, h1', h2'⟩
        have hd' : revDartIdx d.val < 2 * P.graph.edges.length := revDartIdx_lt hd
        refine ⟨⟨hd, h1'⟩, ⟨hd', ?_⟩⟩
        have hreq : dartOfIdx hd' = (dartOfIdx hd).reverse := by
          apply (Dart.indexEquiv P.graph).injective; apply Fin.ext
          change (dartOfIdx hd').index = (dartOfIdx hd).reverse.index
          rw [← revDartIdx_dart_index, dartOfIdx_index, dartOfIdx_index]
        rw [hreq]; exact h2'
    apply decide_eq_decide.mpr
    rw [← hrev_iff]
    by_cases ha : ∃ hd : d.val < 2 * P.graph.edges.length, P.rot.faceId (dartOfIdx hd) = f.val <;>
      by_cases hb : ∃ hd' : revDartIdx d.val < 2 * P.graph.edges.length,
        P.rot.faceId (dartOfIdx hd') = g.val <;>
      simp [ha, hb]
  -- Stage 4b outputs: `cntEqEven[f, c]` and `dualAdj[f, g]`.
  have hy4b_eq : ∀ (f : Fin (kasD Ecap)) (c : Fin (kasD Ecap + 1)),
      y4b ⟨kasWimm Ecap + (f.val * (kasD Ecap + 1) + c.val), by
        have h1 : f.val * (kasD Ecap + 1) + c.val < kasD Ecap * (kasD Ecap + 1) := by
          nlinarith only [f.isLt, c.isLt]
        dsimp only [kasS4bOffAdj_eq] at hfit4b; omega⟩ =
        decide (c.val % 2 = 0 ∧ (∃ f' : P.rot.Face, faceIdOf P f' = f.val) ∧
          oddCnt f = c.val) := by
    intro f c
    have h1 : f.val * (kasD Ecap + 1) + c.val < kasD Ecap * (kasD Ecap + 1) := by
      nlinarith only [f.isLt, c.isLt]
    set rel := f.val * (kasD Ecap + 1) + c.val
    have hfd : rel / (kasD Ecap + 1) = f.val := mul_add_div_right (Nat.succ_pos _) c.isLt
    have hcd : rel % (kasD Ecap + 1) = c.val := mul_add_mod_right c.isLt
    have hnotE : ¬ kasWimm Ecap + rel < kasOffEven Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffEven_eq]; omega
    have hrg : kasWimm Ecap ≤ kasWimm Ecap + rel ∧ kasWimm Ecap + rel < kasS4bOffAdj Ecap := by
      dsimp only [kasS4bOffAdj_eq]; omega
    dsimp only [y4b, kasS4bBlock_eq]
    change (LayeredBlock.oneLayer _ _ _ _ _).eval y4a ⟨kasWimm Ecap + rel, by
      dsimp only [kasS4bOffAdj_eq] at hfit4b; omega⟩ = _
    rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS4bWW_eq, kasS4bTh_eq]
    simp only [and_self, hne0, hnotE, hrg, Nat.add_sub_cancel_left, ↓reduceIte, Bool.false_xor, hfd,
      hcd]
    by_cases hpar : c.val % 2 = 0
    · simp only [hpar, true_and, ↓reduceIte]
      have hsp : ∀ src : Fin (kasWidth Ecap),
          (((if src.val = kasWimm Ecap + f.val then 1 else 0) +
            (if src.val = kasS4aOffCnt Ecap + rel * 2 then 1 else 0)) +
            (if src.val = kasS4aOffCnt Ecap + rel * 2 + 1 then 1 else 0)) * (y4a src).toNat =
          (if src.val = kasWimm Ecap + f.val then 1 else 0) * (y4a src).toNat +
          (if src.val = kasS4aOffCnt Ecap + rel * 2 then 1 else 0) * (y4a src).toNat +
          (if src.val = kasS4aOffCnt Ecap + rel * 2 + 1 then 1 else 0) * (y4a src).toNat :=
        fun _ => by ring
      simp_rw [hsp]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hw0 : kasWimm Ecap + f.val < kasWidth Ecap := by
        have h3 : (kasD Ecap + 1) ^ 3 = (kasD Ecap + 1) * (kasD Ecap + 1) * (kasD Ecap + 1) := by
          ring
        have hDlt : kasD Ecap < kasWimm Ecap := by nlinarith only [hcube, h3]
        have := f.isLt; omega
      have hw1 : kasS4aOffCnt Ecap + rel * 2 < kasWidth Ecap := by
        dsimp only [kasS4aOffCnt_eq]; dsimp only [kasS4aOffBr_eq] at hfit4a; omega
      have hw2 : kasS4aOffCnt Ecap + rel * 2 + 1 < kasWidth Ecap := by
        dsimp only [kasS4aOffCnt_eq]; dsimp only [kasS4aOffBr_eq] at hfit4a; omega
      rw [sum_single_fin y4a _ hw0, sum_single_fin y4a _ hw1, sum_single_fin y4a _ hw2,
        hy4a_isFace f]
      have hc0 := hy4a_cnt f c ⟨0, by omega⟩
      have hc1 := hy4a_cnt f c ⟨1, by omega⟩
      have he0 : (⟨kasS4aOffCnt Ecap + rel * 2, hw1⟩ : Fin (kasWidth Ecap)) =
          ⟨kasS4aOffCnt Ecap + ((f.val * (kasD Ecap + 1) + c.val) * 2 + 0), by
            dsimp only [kasS4aOffCnt_eq]; dsimp only [kasS4aOffBr_eq] at hfit4a; omega⟩ :=
              Fin.ext (by dsimp [rel])
      have he1 : (⟨kasS4aOffCnt Ecap + rel * 2 + 1, hw2⟩ : Fin (kasWidth Ecap)) =
          ⟨kasS4aOffCnt Ecap + ((f.val * (kasD Ecap + 1) + c.val) * 2 + 1), by
            dsimp only [kasS4aOffCnt_eq]; dsimp only [kasS4aOffBr_eq] at hfit4a; omega⟩ :=
              Fin.ext (by dsimp [rel]; omega)
      rw [he0, he1, hc0, hc1]
      simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
      by_cases h1' : ∃ f' : P.rot.Face, faceIdOf P f' = f.val <;>
        by_cases h2' : c.val ≤ oddCnt f <;> by_cases h3' : oddCnt f ≤ c.val
      · have heq : oddCnt f = c.val := by omega
        simp [h1', heq]
      · have hne : oddCnt f ≠ c.val := by omega
        simp [h1', h2', h3', hne]
      · have hne : oddCnt f ≠ c.val := by omega
        simp [h1', h2', h3', hne]
      · omega
      · simp [h1', h2', h3']
      · simp [h1', h2', h3']
      · simp [h1', h2', h3']
      · omega
    · simp [hpar]
  have hy4b_adj : ∀ f g : Fin (kasD Ecap),
      y4b ⟨kasS4bOffAdj Ecap + f.val * kasD Ecap + g.val, by
        have h1 : f.val * kasD Ecap + g.val < kasD Ecap * kasD Ecap := by
          nlinarith only [f.isLt, g.isLt]
        omega⟩ = kasDualAdjMat P f g := by
    intro f g
    have h1 : f.val * kasD Ecap + g.val < kasD Ecap * kasD Ecap := by
      nlinarith only [f.isLt, g.isLt]
    have hnotE : ¬ kasS4bOffAdj Ecap + f.val * kasD Ecap + g.val < kasOffEven Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasS4bOffAdj_eq,
        kasOffEven_eq]; omega
    have hnot1 : ¬ (kasWimm Ecap ≤ kasS4bOffAdj Ecap + f.val * kasD Ecap + g.val ∧
        kasS4bOffAdj Ecap + f.val * kasD Ecap + g.val < kasS4bOffAdj Ecap) := by omega
    have hrg : kasS4bOffAdj Ecap ≤ kasS4bOffAdj Ecap + f.val * kasD Ecap + g.val ∧
        kasS4bOffAdj Ecap + f.val * kasD Ecap + g.val <
        kasS4bOffAdj Ecap + kasD Ecap * kasD Ecap := by omega
    have hsub : kasS4bOffAdj Ecap + f.val * kasD Ecap + g.val - kasS4bOffAdj Ecap =
        f.val * kasD Ecap + g.val := by omega
    have hfd : (f.val * kasD Ecap + g.val) / kasD Ecap = f.val := mul_add_div_right hD g.isLt
    have hgd : (f.val * kasD Ecap + g.val) % kasD Ecap = g.val := mul_add_mod_right g.isLt
    dsimp only [y4b, kasS4bBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    unfold kasDualAdjMat; dsimp only [kasS4bWW_eq, kasS4bTh_eq]
    simp only [and_self, hne0, hnotE, hnot1, hrg, hsub, ↓reduceIte, Bool.false_xor, hfd, hgd]
    apply decide_eq_decide.mpr
    constructor
    · intro hge
      have hpos : 0 < ∑ src : Fin (kasWidth Ecap),
          (if f.val ≠ g.val ∧ kasS4aOffBr Ecap ≤ src.val ∧
              src.val < kasS4aOffBr Ecap + kasD Ecap * kasD Ecap * kasD Ecap ∧
              (src.val - kasS4aOffBr Ecap) % (kasD Ecap * kasD Ecap) =
                f.val * kasD Ecap + g.val then 1 else 0) * (y4a src).toNat := by omega
      obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have hc : f.val ≠ g.val ∧ kasS4aOffBr Ecap ≤ src.val ∧
          src.val < kasS4aOffBr Ecap + kasD Ecap * kasD Ecap * kasD Ecap ∧
          (src.val - kasS4aOffBr Ecap) % (kasD Ecap * kasD Ecap) = f.val * kasD Ecap + g.val := by
        by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
      have hy4at : y4a src = true := by
        by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
      have hlt_rel : src.val - kasS4aOffBr Ecap < kasD Ecap * (kasD Ecap * kasD Ecap) := by
        have h1 := hc.2.1; have h2 := hc.2.2.1; rw [← Nat.mul_assoc]; omega
      let d : Fin (kasD Ecap) := ⟨(src.val - kasS4aOffBr Ecap) / (kasD Ecap * kasD Ecap),
        Nat.div_lt_of_lt_mul (mul_comm (kasD Ecap) (kasD Ecap * kasD Ecap) ▸ hlt_rel)⟩
      have hlt_s : kasS4aOffBr Ecap + ((d.val * kasD Ecap + f.val) * kasD Ecap +
        g.val) < kasWidth Ecap := by
        have h1' : d.val * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
          nlinarith only [d.isLt, f.isLt]
        have h2' : (d.val * kasD Ecap + f.val) * kasD Ecap +
          g.val < kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [h1', g.isLt]
        omega
      have hsrc : src = ⟨kasS4aOffBr Ecap + ((d.val * kasD Ecap + f.val) * kasD Ecap + g.val),
          hlt_s⟩ := by
        apply Fin.ext; dsimp [d]
        have e1 := Nat.div_add_mod (src.val - kasS4aOffBr Ecap) (kasD Ecap * kasD Ecap)
        rw [hc.2.2.2] at e1
        have hmul : (src.val - kasS4aOffBr Ecap) / (kasD Ecap * kasD Ecap) *
            (kasD Ecap * kasD Ecap) + (f.val * kasD Ecap + g.val) =
            ((src.val - kasS4aOffBr Ecap) / (kasD Ecap * kasD Ecap) * kasD Ecap + f.val) *
              kasD Ecap + g.val := by ring
        rw [mul_comm (kasD Ecap * kasD Ecap)] at e1; omega
      rw [hsrc, hy4a_br d f g, decide_eq_true_eq] at hy4at
      obtain ⟨hd, h1', h2'⟩ := hy4at
      exact ⟨fun heq => hc.1 (congrArg Fin.val heq), dartOfIdx hd, h1', h2'⟩
    · rintro ⟨hne, d, h1', h2'⟩
      have hd_lt : d.index < kasD Ecap :=
        lt_of_lt_of_le (dart_index_lt d) (by dsimp only [kasD_eq]; omega)
      have hne' : f.val ≠ g.val := fun h => hne (Fin.ext h)
      let w : Fin (kasWidth Ecap) :=
        ⟨kasS4aOffBr Ecap + ((d.index * kasD Ecap + f.val) * kasD Ecap + g.val), by
          have : d.index * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
            nlinarith only [hd_lt, f.isLt]
          have : (d.index * kasD Ecap + f.val) * kasD Ecap + g.val <
              kasD Ecap * kasD Ecap * kasD Ecap := by nlinarith only [this, g.isLt]
          omega⟩
      have hterm : 1 ≤ (if f.val ≠ g.val ∧ kasS4aOffBr Ecap ≤ w.val ∧
          w.val < kasS4aOffBr Ecap + kasD Ecap * kasD Ecap * kasD Ecap ∧
          (w.val - kasS4aOffBr Ecap) % (kasD Ecap * kasD Ecap) = f.val * kasD Ecap + g.val
          then 1 else 0) * (y4a w).toNat := by
        have hlt_br : (d.index * kasD Ecap + f.val) * kasD Ecap + g.val <
            kasD Ecap * kasD Ecap * kasD Ecap := by
          have : d.index * kasD Ecap + f.val < kasD Ecap * kasD Ecap := by
            nlinarith only [hd_lt, f.isLt]
          nlinarith only [this, g.isLt]
        have hmod : ((d.index * kasD Ecap + f.val) * kasD Ecap + g.val) %
            (kasD Ecap * kasD Ecap) = f.val * kasD Ecap + g.val := by
          rw [show (d.index * kasD Ecap + f.val) * kasD Ecap + g.val =
            d.index * (kasD Ecap * kasD Ecap) + (f.val * kasD Ecap + g.val) by ring]
          exact mul_add_mod_right h1
        have hc : f.val ≠ g.val ∧ kasS4aOffBr Ecap ≤ w.val ∧
            w.val < kasS4aOffBr Ecap + kasD Ecap * kasD Ecap * kasD Ecap ∧
            (w.val - kasS4aOffBr Ecap) % (kasD Ecap * kasD Ecap) = f.val * kasD Ecap + g.val :=
          ⟨hne', Nat.le_add_right _ _, by dsimp [w]; omega, by
            dsimp [w]; rw [Nat.add_sub_cancel_left]; exact hmod⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
        dsimp only [w]; rw [hy4a_br ⟨d.index, hd_lt⟩ f g]
        have hex : ∃ hd : d.index < 2 * P.graph.edges.length,
            P.rot.faceId (dartOfIdx hd) = f.val ∧ P.rot.faceId (dartOfIdx hd).reverse = g.val :=
          ⟨(dart_index_lt d), by rw [dartOfIdx_eq_of_index]; exact ⟨h1', h2'⟩⟩
        rw [decide_eq_true hex]; decide
      exact one_le_sum_of_mem w hterm
  -- Stage 4c outputs: `faceEvenBase` in Slot C and `boolPowBank (kasDualAdjMat P)` in banks 1..D+1.
  have hy4c_even : ∀ f : Fin (kasD Ecap),
      y4c ⟨kasOffEven Ecap + f.val, by
        dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffEven_eq]; omega⟩ =
        decide (∃ f' : P.rot.Face, faceIdOf P f' = f.val ∧
          !(faceOrientParity P.rot (fun _ => false) f') = true) := by
    intro f
    have hnotE : ¬ kasOffEven Ecap + f.val < kasOffEven Ecap := by omega
    have hrg : kasOffEven Ecap ≤ kasOffEven Ecap + f.val ∧
        kasOffEven Ecap + f.val < kasOffPE Ecap := by dsimp only [kasOffEven_eq, kasOffPE_eq]; omega
    have hnotW : ¬ kasWimm Ecap ≤ kasOffEven Ecap + f.val := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffEven_eq]; omega
    dsimp only [y4c, kasS4cBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS4cWW_eq, kasS4cTh_eq]
    simp only [and_self, hne0, hnotE, hrg, hnotW, Nat.add_sub_cancel_left, ↓reduceIte,
      Bool.false_xor]
    apply decide_eq_decide.mpr
    constructor
    · intro hge
      have hpos : 0 < ∑ src : Fin (kasWidth Ecap),
          (if kasWimm Ecap + f.val * (kasD Ecap + 1) ≤ src.val ∧
              src.val < kasWimm Ecap + (f.val + 1) * (kasD Ecap + 1) then 1 else 0) *
            (y4b src).toNat := by omega
      obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have hc : kasWimm Ecap + f.val * (kasD Ecap + 1) ≤ src.val ∧
          src.val < kasWimm Ecap + (f.val + 1) * (kasD Ecap + 1) := by
        by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
      have hy4bt : y4b src = true := by
        by_contra hf; exact hnz (by rw [Bool.eq_false_iff.mpr hf, Bool.toNat_false, mul_zero])
      have hmul : (f.val + 1) * (kasD Ecap + 1) = f.val * (kasD Ecap + 1) + (kasD Ecap + 1) := by
        ring
      let c : Fin (kasD Ecap + 1) := ⟨src.val - (kasWimm Ecap + f.val * (kasD Ecap + 1)), by omega⟩
      have hlt_s : kasWimm Ecap + (f.val * (kasD Ecap + 1) + c.val) < kasWidth Ecap := by
        dsimp [c]; omega
      have hsrc : src = ⟨kasWimm Ecap + (f.val * (kasD Ecap + 1) + c.val), hlt_s⟩ :=
        Fin.ext (by dsimp [c]; omega)
      rw [hsrc, hy4b_eq f c, decide_eq_true_eq] at hy4bt
      obtain ⟨hpar, ⟨f', hf'⟩, hcnt⟩ := hy4bt
      refine ⟨f', hf', ?_⟩
      rw [faceOrientParity_false_eq_card]
      have hcard_eq : (@Finset.filter _ (fun d : Dart P.graph =>
          (Quotient.mk _ d : P.rot.Face) = f' ∧ d.index % 2 = 1)
          (fun _ => Classical.propDecidable _) Finset.univ).card = oddCnt f := by
        congr 1; ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_left fun _ => ?_
        constructor
        · intro hq; rw [← faceIdOf_mk, hq, hf']
        · intro hfid; exact faceIdOf_injective P ((faceIdOf_mk P d).trans (hfid.trans hf'.symm))
      rw [hcard_eq, hcnt]; simp [show c.val % 2 ≠ 1 by omega]
    · rintro ⟨f', hf', hpar⟩
      let c : Fin (kasD Ecap + 1) := ⟨oddCnt f, Nat.lt_succ_of_le (hoddCnt_le f)⟩
      have hcard_eq : (@Finset.filter _ (fun d : Dart P.graph =>
          (Quotient.mk _ d : P.rot.Face) = f' ∧ d.index % 2 = 1)
          (fun _ => Classical.propDecidable _) Finset.univ).card = oddCnt f := by
        congr 1; ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_left fun _ => ?_
        constructor
        · intro hq; rw [← faceIdOf_mk, hq, hf']
        · intro hfid; exact faceIdOf_injective P ((faceIdOf_mk P d).trans (hfid.trans hf'.symm))
      rw [faceOrientParity_false_eq_card, hcard_eq] at hpar
      have hceven : c.val % 2 = 0 := by
        dsimp [c]
        have hne1 : oddCnt f % 2 ≠ 1 := by
          intro h1; rw [decide_eq_true h1] at hpar; cases hpar
        omega
      let w : Fin (kasWidth Ecap) := ⟨kasWimm Ecap + (f.val * (kasD Ecap + 1) + c.val), by
        have : f.val * (kasD Ecap + 1) + c.val < kasD Ecap * (kasD Ecap + 1) := by
          nlinarith only [f.isLt, c.isLt]
        dsimp only [kasS4bOffAdj_eq] at hfit4b; omega⟩
      have hterm : 1 ≤ (if kasWimm Ecap + f.val * (kasD Ecap + 1) ≤ w.val ∧
          w.val < kasWimm Ecap + (f.val + 1) * (kasD Ecap + 1) then 1 else 0) * (y4b w).toNat := by
        have hmul : (f.val + 1) * (kasD Ecap + 1) = f.val * (kasD Ecap + 1) + (kasD Ecap + 1) := by
          ring
        have hc : kasWimm Ecap + f.val * (kasD Ecap + 1) ≤ w.val ∧
            w.val < kasWimm Ecap + (f.val + 1) * (kasD Ecap + 1) := by dsimp [w]; omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul]
        dsimp only [w]; rw [hy4b_eq f c]
        have hok : c.val % 2 = 0 ∧ (∃ f' : P.rot.Face, faceIdOf P f' = f.val) ∧
            oddCnt f = c.val := ⟨hceven, ⟨f', hf'⟩, rfl⟩
        rw [decide_eq_true hok]; decide
      exact one_le_sum_of_mem w hterm
  have hy4c_bank : ∀ t : Fin (kasD Ecap + 1),
      EncodesBoolBank (boolPowBank (kasDualAdjMat (Ecap :=
        Ecap) P) (kasL Ecap) t.val) fun i : Fin (kasWimm Ecap) =>
        y4c ⟨kasWimm Ecap + (t.val * kasWimm Ecap + i.val), by
          have := LayeredBlock.mul_add_lt_mul (W := kasWimm Ecap) t.isLt i.isLt
          dsimp only [kasWidth_eq]; omega⟩ := by
    intro t q f g hbw
    have hbw_lt : boolMatWire (kasD Ecap) q.val f.val g.val <
        2 ^ kasL Ecap * kasD Ecap * kasD Ecap := by
      dsimp only [boolMatWire_eq]
      have h1 : q.val * kasD Ecap + f.val < 2 ^ kasL Ecap * kasD Ecap := by
        nlinarith only [q.isLt, f.isLt]
      nlinarith only [h1, g.isLt]
    obtain ⟨hq_d, hf_d, hg_d⟩ := boolMatWire_decode (q := q.val) f.isLt g.isLt
    have hdivT : (t.val * kasWimm Ecap + boolMatWire (kasD Ecap) q.val f.val g.val) /
        kasWimm Ecap = t.val := mul_add_div_right hW hbw
    have hmodT : (t.val * kasWimm Ecap + boolMatWire (kasD Ecap) q.val f.val g.val) %
        kasWimm Ecap = boolMatWire (kasD Ecap) q.val f.val g.val := mul_add_mod_right hbw
    have hnotE : ¬ kasWimm Ecap + (t.val * kasWimm Ecap +
        boolMatWire (kasD Ecap) q.val f.val g.val) < kasOffEven Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffEven_eq]; omega
    have hnotC : ¬ (kasOffEven Ecap ≤ kasWimm Ecap + (t.val * kasWimm Ecap +
          boolMatWire (kasD Ecap) q.val f.val g.val) ∧
        kasWimm Ecap + (t.val * kasWimm Ecap +
          boolMatWire (kasD Ecap) q.val f.val g.val) < kasOffPE Ecap) := by
      dsimp only [kasCarryEnd_eq] at hCE; omega
    have hgeW : kasWimm Ecap ≤ kasWimm Ecap + (t.val * kasWimm Ecap +
        boolMatWire (kasD Ecap) q.val f.val g.val) := Nat.le_add_right _ _
    have htle : t.val ≤ kasD Ecap := Nat.lt_succ_iff.mp t.isLt
    dsimp only [y4c, kasS4cBlock_eq]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [kasS4cWW_eq, kasS4cTh_eq, boolPowBank_apply]
    simp only [and_self, hne0, hnotE, hnotC, hgeW, Nat.add_sub_cancel_left, hdivT, hmodT, htle,
      hbw_lt, and_self, ↓reduceIte, Bool.false_xor, hg_d, hf_d, hq_d]
    by_cases hfg : f.val = g.val
    · have hfin : f = g := Fin.ext hfg
      subst hfin
      split_ifs <;> simp [boolReflMat_apply, boolMatOne_apply]
    · have hfin : f ≠ g := fun h => hfg (congrArg Fin.val h)
      by_cases hqt : q.val < t.val
      · simp only [ne_eq, hqt, hfg, hfin, not_false_eq_true, and_self, ↓reduceIte,
          boolReflMat_apply, decide_false, Bool.false_or]
        have hw : kasS4bOffAdj Ecap + f.val * kasD Ecap + g.val < kasWidth Ecap := by
          have : f.val * kasD Ecap + g.val < kasD Ecap * kasD Ecap := by
            nlinarith only [f.isLt, g.isLt]
          omega
        rw [sum_single_fin y4b _ hw, hy4b_adj f g, bool_one_le_toNat]
      · simp [hqt, hfg, hfin, boolMatOne_apply]
  -- Stage 5 (`kasImmStage`): leaves bank 0 untouched, computes `reachLe[t, f, g]`.
  refine ⟨fun d f hlt => ?_, fun e hlt => ?_, fun f hlt => ?_, fun t f g => ?_⟩
  · have hltE : d.val * kasD Ecap + f.val < kasOffEven Ecap := by
      dsimp only [kasOffEven_eq]; nlinarith only [d.isLt, f.isLt]
    have hltW : d.val * kasD Ecap + f.val < kasWimm Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffEven_eq] at hltE; omega
    exact (kasImmStage_eval_bank0 y4c _ hltW).trans
      ((hcarry _ hltE).2.2.trans (hface d f hlt))
  · have hltE : kasOffPres Ecap + e.val < kasOffEven Ecap := by
      dsimp only [kasOffPres_eq, kasOffEven_eq]; omega
    have hltW : kasOffPres Ecap + e.val < kasWimm Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffEven_eq] at hltE; omega
    exact (kasImmStage_eval_bank0 y4c _ hltW).trans
      ((hcarry _ hltE).2.2.trans (hpres e hlt))
  · have hltW : kasOffEven Ecap + f.val < kasWimm Ecap := by
      dsimp only [kasCarryEnd_eq, kasOffPE_eq] at hCE; dsimp only [kasOffEven_eq]; omega
    exact (kasImmStage_eval_bank0 y4c _ hltW).trans
      ((hy4c_even f).trans (decide_eq_decide.mpr Iff.rfl))
  · exact kasImmStage_eval_copy hEcap y4c t _ (hy4c_bank t) f g


end KasEval

end Papers.arxiv_2512_09374
