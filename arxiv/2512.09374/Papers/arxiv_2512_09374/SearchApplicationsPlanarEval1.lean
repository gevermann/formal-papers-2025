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

public import Papers.arxiv_2512_09374.SearchApplicationsPlanarCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Planar Matching `TC¹` Evaluation Helpers and Stages 1–4 Correctness

Proves primal reachability, bit-matching, and Stages 1–4 semantic evaluation
(`ValidPlanarQueryWord`, `planar_stages14_eval`) for `planarCircuitUniform cW isRB`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity Cslib.Complexity.Graph Polynomial Matrix

/-! ### 1. Primal Reachability & Helper Lemmas -/

section PlanarEvalHelpers

theorem pl_sum_ite_one_eq_card {W : ℕ} (P : Fin W → Prop) [DecidablePred P]
    (x : Fin W → Bool) :
    (∑ s : Fin W, (if P s then 1 else 0) * (x s).toNat) =
      (Finset.univ.filter fun s : Fin W => P s ∧ x s = true).card := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hP : P s <;> cases hx : x s <;> simp [hP]

theorem pl_sum_single {W : ℕ} (s0 : Fin W) (x : Fin W → Bool) :
    (∑ s : Fin W, (if s.val = s0.val then 1 else 0) * (x s).toNat) = (x s0).toNat := by
  rw [Finset.sum_eq_single s0]
  · simp
  · intro s _ hne; simp [show s.val ≠ s0.val from fun h => hne (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pl_sum_two {W : ℕ} {s1 s2 : Fin W} (h12 : s1.val ≠ s2.val) (x : Fin W → Bool) :
    (∑ s : Fin W, (if s.val = s1.val ∨ s.val = s2.val then 1 else 0) * (x s).toNat) =
      (x s1).toNat + (x s2).toNat := by
  have hn : s1 ≠ s2 := fun h => h12 (congrArg Fin.val h)
  rw [← Finset.sum_subset (Finset.subset_univ ({s1, s2} : Finset (Fin W)))]
  · rw [Finset.sum_pair hn]; simp
  · intro s _ hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    simp [show s.val ≠ s1.val from fun h => hs.1 (Fin.ext h),
      show s.val ≠ s2.val from fun h => hs.2 (Fin.ext h)]

theorem pl_sum_four {W : ℕ} {s1 s2 s3 s4 : Fin W}
    (h12 : s1.val ≠ s2.val) (h13 : s1.val ≠ s3.val) (h14 : s1.val ≠ s4.val)
    (h23 : s2.val ≠ s3.val) (h24 : s2.val ≠ s4.val) (h34 : s3.val ≠ s4.val)
    (x : Fin W → Bool) :
    (∑ s : Fin W, (if s.val = s1.val ∨ s.val = s2.val ∨ s.val = s3.val ∨ s.val = s4.val
      then 1 else 0) * (x s).toNat) =
      (x s1).toNat + (x s2).toNat + (x s3).toNat + (x s4).toNat := by
  have n12 : s1 ≠ s2 := fun h => h12 (congrArg Fin.val h)
  have n13 : s1 ≠ s3 := fun h => h13 (congrArg Fin.val h)
  have n14 : s1 ≠ s4 := fun h => h14 (congrArg Fin.val h)
  have n23 : s2 ≠ s3 := fun h => h23 (congrArg Fin.val h)
  have n24 : s2 ≠ s4 := fun h => h24 (congrArg Fin.val h)
  have n34 : s3 ≠ s4 := fun h => h34 (congrArg Fin.val h)
  rw [← Finset.sum_subset (Finset.subset_univ ({s1, s2, s3, s4} : Finset (Fin W)))]
  · rw [Finset.sum_insert (by simp [n12, n13, n14]),
      Finset.sum_insert (by simp [n23, n24]), Finset.sum_pair n34]
    simp; omega
  · intro s _ hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    simp [show s.val ≠ s1.val from fun h => hs.1 (Fin.ext h),
      show s.val ≠ s2.val from fun h => hs.2.1 (Fin.ext h),
      show s.val ≠ s3.val from fun h => hs.2.2.1 (Fin.ext h),
      show s.val ≠ s4.val from fun h => hs.2.2.2 (Fin.ext h)]

theorem pl_bitMatch_sum_eq {W off b val d : ℕ} (hval : val < 2 ^ b)
    (h2 : 2 * (off + b) ≤ W) (xLit : Fin W → Bool)
    (hpos : ∀ bit (_hb : bit < b) (hw : 2 * (off + bit) < W),
      xLit ⟨2 * (off + bit), hw⟩ = Nat.testBit val bit)
    (hneg : ∀ bit (_hb : bit < b) (hw : 2 * (off + bit) + 1 < W),
      xLit ⟨2 * (off + bit) + 1, hw⟩ = !(Nat.testBit val bit)) :
    (∑ src : Fin W,
      (if 2 * off ≤ src.val ∧ src.val < 2 * (off + b) then
        if (src.val - 2 * off) % 2 =
            (if decide ((d / 2 ^ min ((src.val - 2 * off) / 2) b) % 2 = 1) then 0 else 1)
        then 1 else 0 else 0) * (xLit src).toNat) =
    ∑ bit ∈ Finset.range b, if Nat.testBit val bit = Nat.testBit d bit then 1 else 0 := by
  let _ := hval
  let f : Fin b → Fin W := fun bit =>
    ⟨2 * (off + bit.val) + (if Nat.testBit d bit.val then 0 else 1), by
      have := bit.isLt; split_ifs <;> omega⟩
  have hfinj : Function.Injective f := fun a c h => Fin.ext (by
    have hv := congrArg Fin.val h; dsimp only [f] at hv; split_ifs at hv <;> omega)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a _ c _ h => hfinj h)]
    have hterm : ∀ bit : Fin b,
        (if 2 * off ≤ (f bit).val ∧ (f bit).val < 2 * (off + b) then
          if ((f bit).val - 2 * off) % 2 =
              (if decide ((d / 2 ^ min (((f bit).val - 2 * off) / 2) b) % 2 = 1) then 0 else 1)
          then 1 else 0 else 0) * (xLit (f bit)).toNat =
        if Nat.testBit val bit.val = Nat.testBit d bit.val then 1 else 0 := by
      intro bit
      have hlt := bit.isLt
      have hr : 2 * off ≤ (f bit).val ∧ (f bit).val < 2 * (off + b) := by
        dsimp only [f]; split_ifs <;> omega
      have hdiv : ((f bit).val - 2 * off) / 2 = bit.val := by dsimp only [f]; split_ifs <;> omega
      have hmod : ((f bit).val - 2 * off) % 2 = if Nat.testBit d bit.val then 0 else 1 := by
        dsimp only [f]; split_ifs <;> omega
      have htb : decide ((d / 2 ^ min bit.val b) % 2 = 1) = Nat.testBit d bit.val := by
        rw [min_eq_left hlt.le, ← Nat.testBit_eq_decide_div_mod_eq]
      rw [ite_eq_left hr, hdiv, htb, hmod, ite_eq_left rfl, one_mul]
      cases hdb : Nat.testBit d bit.val
      · have hfeq : f bit = ⟨2 * (off + bit.val) + 1, by omega⟩ := Fin.ext (by simp [f, hdb])
        rw [hfeq, hneg bit.val hlt (by omega)]
        cases Nat.testBit val bit.val <;> rfl
      · have hfeq : f bit = ⟨2 * (off + bit.val), by omega⟩ := Fin.ext (by simp [f, hdb])
        rw [hfeq, hpos bit.val hlt (by omega)]
        cases Nat.testBit val bit.val <;> rfl
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => if Nat.testBit val k = Nat.testBit d k then 1 else 0)]
  · intro src _ hnot
    by_cases h1 : 2 * off ≤ src.val ∧ src.val < 2 * (off + b)
    · have hbit : (src.val - 2 * off) / 2 < b := by omega
      have htb : decide ((d / 2 ^ min ((src.val - 2 * off) / 2) b) % 2 = 1) =
          Nat.testBit d ((src.val - 2 * off) / 2) := by
        rw [min_eq_left hbit.le, ← Nat.testBit_eq_decide_div_mod_eq]
      by_cases h2 : (src.val - 2 * off) % 2 =
          (if decide ((d / 2 ^ min ((src.val - 2 * off) / 2) b) % 2 = 1) then 0 else 1)
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨⟨(src.val - 2 * off) / 2, hbit⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; dsimp only [f]; rw [htb] at h2; omega
      · simp only [decide_eq_true_eq] at h2
        simp [h1, h2]
    · simp [h1]

theorem pl_sum_range_eq_iff (b : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    b ≤ (∑ i ∈ Finset.range b, if P i then 1 else 0) ↔ ∀ i < b, P i := by
  have hle : ∀ i ∈ Finset.range b, (if P i then 1 else 0) ≤ 1 := fun _ _ => by split_ifs <;> omega
  constructor
  · intro hge i hi
    by_contra hni
    have hlt : (∑ k ∈ Finset.range b, if P k then 1 else 0) < ∑ _k ∈ Finset.range b, 1 :=
      Finset.sum_lt_sum hle ⟨i, Finset.mem_range.mpr hi, by simp [hni]⟩
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hlt; omega
  · intro hall
    have heq : (∑ i ∈ Finset.range b, if P i then 1 else 0) = ∑ _i ∈ Finset.range b, 1 :=
      Finset.sum_congr rfl fun i hi => by simp [hall i (Finset.mem_range.mp hi)]
    simp [heq]

theorem pl_nat_eq_iff_testBit {a d b : ℕ} (ha : a < 2 ^ b) (hd : d < 2 ^ b) :
    a = d ↔ ∀ bit < b, Nat.testBit a bit = Nat.testBit d bit := by
  constructor
  · rintro rfl _ _; rfl
  · intro h; refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases hi : i < b
    · exact h i hi
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- Reflexive primal adjacency matrix of `P : SimplePlanarGraph m` on `Fin (2 * m)`. -/
@[expose] def primalAdjMat {m : ℕ} (P : SimplePlanarGraph m) : Fin (2 * m) → Fin (2 * m) → Bool :=
  fun u v => decide (u = v ∨ ∃ e : Fin P.graph.edges.length,
    ((P.graph.edges[e]).1 = u.val ∧ (P.graph.edges[e]).2 = v.val) ∨
    ((P.graph.edges[e]).1 = v.val ∧ (P.graph.edges[e]).2 = u.val))

theorem primalAdjMat_iff_induced_adj {m : ℕ} (P : SimplePlanarGraph m) (u v : Fin (2 * m)) :
    primalAdjMat P u v = true ↔
      u = v ∨ P.graph.induced.Adj ⟨u.val, by rw [P.vertices_eq, List.mem_range]; exact u.isLt⟩
        ⟨v.val, by rw [P.vertices_eq, List.mem_range]; exact v.isLt⟩ := by
  unfold primalAdjMat
  rw [decide_eq_true_eq]
  apply or_congr_right
  constructor
  · rintro ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨fun heq => P.no_loops e (by rw [h1, h2]; exact heq), Or.inl ?_⟩
      change (u.val, v.val) ∈ P.graph.edges
      rw [← h1, ← h2]; exact List.getElem_mem e.isLt
    · refine ⟨fun heq => P.no_loops e (by rw [h1, h2]; exact heq.symm), Or.inr ?_⟩
      change (v.val, u.val) ∈ P.graph.edges
      rw [← h1, ← h2]; exact List.getElem_mem e.isLt
  · rintro ⟨_, hmem | hmem⟩
    · obtain ⟨e, he⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨e, he.choose⟩, Or.inl ⟨congrArg Prod.fst he.choose_spec,
        congrArg Prod.snd he.choose_spec⟩⟩
    · obtain ⟨e, he⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨e, he.choose⟩, Or.inr ⟨congrArg Prod.fst he.choose_spec,
        congrArg Prod.snd he.choose_spec⟩⟩

theorem boolMatListProd_primalAdj_iff {m L : ℕ} (hL : 2 * m ≤ 2 ^ L)
    (P : SimplePlanarGraph m) (u v : Fin (2 * m)) :
    boolMatListProd (List.ofFn fun _ : Fin (2 ^ L) => primalAdjMat P) u v = true ↔
      RotationCertificate.SameComponent P.graph u.val v.val := by
  have hmem : ∀ w : Fin (2 * m), w.val ∈ P.graph.vertices := fun w => by
    rw [P.vertices_eq, List.mem_range]; exact w.isLt
  have hpow : ∀ k (a b : Fin (2 * m)),
      boolMatListProd (List.replicate k (primalAdjMat P)) a b = true ↔
        ∃ p : P.graph.induced.Walk ⟨a.val, hmem a⟩ ⟨b.val, hmem b⟩, p.length ≤ k := by
    intro k
    induction k with
    | zero =>
      intro a b
      simp only [List.replicate_zero, boolMatListProd_nil, boolMatOne_apply, decide_eq_true_eq,
      Nat.le_zero]
      constructor
      · rintro rfl; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · rintro ⟨p, hp⟩
        exact Fin.ext (congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero hp))
    | succ k ih =>
      intro a b
      rw [List.replicate_succ, boolMatListProd_cons, boolMatMul_apply, decide_eq_true_eq]
      constructor
      · rintro ⟨c, hac, hcb⟩
        obtain ⟨p, hp⟩ := (ih c b).mp hcb
        rcases (primalAdjMat_iff_induced_adj P a c).mp hac with rfl | hadj
        · exact ⟨p, by omega⟩
        · exact ⟨SimpleGraph.Walk.cons hadj p, by simp; omega⟩
      · rintro ⟨p, hp⟩
        have hstep : ∀ {va vb : {x // x ∈ P.graph.vertices}}
            (p : P.graph.induced.Walk va vb), p.length ≤ k + 1 →
            ∀ (a b : Fin (2 * m)), va.1 = a.val → vb.1 = b.val →
              ∃ c : Fin (2 * m), primalAdjMat P a c = true ∧
                boolMatListProd (List.replicate k (primalAdjMat P)) c b = true := by
          intro va vb p hp a b hva hvb
          cases p with
          | nil =>
            have hab : a = b := Fin.ext (hva.symm.trans hvb)
            subst hab
            exact ⟨a, (primalAdjMat_iff_induced_adj P a a).mpr (Or.inl rfl),
              (ih a a).mpr ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩⟩
          | @cons _ mid _ hadj rest =>
            have hmid_lt : mid.1 < 2 * m := by
              have hx : mid.1 ∈ List.range (2 * m) := P.vertices_eq ▸ mid.2
              exact List.mem_range.mp hx
            have ha_eq : va = ⟨a.val, hmem a⟩ := Subtype.ext hva
            have hb_eq : vb = ⟨b.val, hmem b⟩ := Subtype.ext hvb
            have hmid_eq : mid = ⟨(⟨mid.1, hmid_lt⟩ : Fin (2 * m)).val, hmem ⟨mid.1, hmid_lt⟩⟩ :=
              Subtype.ext rfl
            have hlen_rest : rest.length ≤ k := by simp at hp; omega
            rw [ha_eq, hmid_eq] at hadj
            exact ⟨⟨mid.1, hmid_lt⟩, (primalAdjMat_iff_induced_adj P a ⟨mid.1, hmid_lt⟩).mpr
              (Or.inr hadj), (ih ⟨mid.1, hmid_lt⟩ b).mpr
                ⟨rest.copy hmid_eq hb_eq, by simpa using hlen_rest⟩⟩
        exact hstep p hp a b rfl rfl
  have hrep : (List.ofFn fun _ : Fin (2 ^ L) => primalAdjMat P) =
      List.replicate (2 ^ L) (primalAdjMat P) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  rw [hrep, hpow (2 ^ L) u v]
  constructor
  · rintro ⟨p, _⟩
    exact ⟨hmem u, hmem v, ⟨p⟩⟩
  · rintro ⟨_, _, ⟨p⟩⟩
    let q := p.toPath
    have hcard : Fintype.card {x // x ∈ P.graph.vertices} = 2 * m := by
      have heq : {x // x ∈ P.graph.vertices} ≃ Fin (2 * m) :=
        { toFun := fun x => ⟨x.1, by
            have hx : x.1 ∈ List.range (2 * m) := P.vertices_eq ▸ x.2
            exact List.mem_range.mp hx⟩
          invFun := fun i => ⟨i.val, hmem i⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Fin.ext rfl }
      rw [Fintype.card_congr heq, Fintype.card_fin]
    have hlen : q.1.length ≤ 2 * m := by
      have hnodup := q.2.support_nodup
      have hle := List.Nodup.length_le_card hnodup
      rw [SimpleGraph.Walk.length_support, hcard] at hle; omega
    exact ⟨q.1, hlen.trans hL⟩

theorem plWtot_all_bounds (cW : ℕ) (isRB : Bool) (L : ℕ) :
    plKasEnd cW isRB L ≤ plWtot cW isRB L ∧
    plS3aEnd cW isRB L ≤ plWtot cW isRB L ∧
    plS3bEnd cW isRB L ≤ plWtot cW isRB L ∧
    plS5aEnd cW isRB L ≤ plWtot cW isRB L ∧
    plS5bEnd cW isRB L ≤ plWtot cW isRB L ∧
    plS5cEnd cW isRB L ≤ plWtot cW isRB L ∧
    plPSWL cW isRB L ≤ plWtot cW isRB L ∧
    plS8End cW isRB L ≤ plWtot cW isRB L := by
  dsimp only [plWtot_eq]; omega

end PlanarEvalHelpers

/-! ### 2. Unified Semantic Correctness of `planarCircuitUniform` -/

section PlanarCircuitEval

/-- Specification that bitstring `w` of length `planarQueryLen cW isRB m` encodes a valid weighted
planar query `(P, isRed, kRed, W, thr)`. -/
structure ValidPlanarQueryWord (cW : ℕ) (isRB : Bool) (m : ℕ)
    (P : SimplePlanarGraph m) (isRed : Fin P.graph.edges.length → Bool) (kRed : Fin (m + 1))
    (W : Fin (planarEcap m) → ℕ) (thr : ℕ) (w : List Bool) : Prop where
  hm : 1 ≤ m
  hW_lt : ∀ e, W e < 2 ^ srchBFn (planarEcap m) (planarInBits cW m)
  hthr_lt : thr < 2 ^ srchBFn (planarEcap m) (planarInBits cW m)
  hlen : w.length = planarQueryLen cW isRB m
  hpres : ∀ (e : Fin (planarEcap m)) (h : e.val < w.length),
    w[e.val]'h = decide (e.val < P.graph.edges.length)
  hend0 : ∀ (e : Fin (planarEcap m)) (u : Fin (planarV m))
      (h : planarEcap m + (e.val * planarV m + u.val) < w.length),
    w[planarEcap m + (e.val * planarV m + u.val)]'h =
      if he : e.val < P.graph.edges.length then decide ((P.graph.edges[e.val]'he).1 = u.val)
      else false
  hend1 : ∀ (e : Fin (planarEcap m)) (v : Fin (planarV m))
      (h : planarEcap m + planarEcap m * planarV m + (e.val * planarV m + v.val) < w.length),
    w[planarEcap m + planarEcap m * planarV m + (e.val * planarV m + v.val)]'h =
      if he : e.val < P.graph.edges.length then decide ((P.graph.edges[e.val]'he).2 = v.val)
      else false
  hface : ∀ (d d' : Fin (kasD (planarEcap m)))
      (h : planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m +
        (d.val * kasD (planarEcap m) + d'.val) < w.length),
    w[planarEcap m + planarEcap m * planarV m + planarEcap m * planarV m +
        (d.val * kasD (planarEcap m) + d'.val)]'h =
      decide (∃ hd : d.val < 2 * P.graph.edges.length,
        (P.rot.faceNext (dartOfIdx hd)).index = d'.val)
  hred : isRB = true → ∀ (e : Fin (planarEcap m))
      (h : planarInstLen cW m + e.val < w.length),
    w[planarInstLen cW m + e.val]'h =
      if he : e.val < P.graph.edges.length then isRed ⟨e.val, he⟩ else false
  hkred : isRB = true → ∀ (r : Fin (m + 1))
      (h : planarInstLen cW m + planarEcap m + r.val < w.length),
    w[planarInstLen cW m + planarEcap m + r.val]'h = decide (r = kRed)
  hred0 : isRB = false → (∀ e, isRed e = false) ∧ kRed.val = 0
  hWbit : ∀ (e : Fin (planarEcap m)) (bit : ℕ)
      (_hb : bit < srchBFn (planarEcap m) (planarInBits cW m))
      (h : planarGenInstLen cW isRB m + e.val * srchBFn (planarEcap m) (planarInBits cW m) +
        bit < w.length),
    w[planarGenInstLen cW isRB m + e.val * srchBFn (planarEcap m) (planarInBits cW m) + bit]'h =
      Nat.testBit (W e) bit
  hTbit : ∀ (bit : ℕ) (_hb : bit < srchBFn (planarEcap m) (planarInBits cW m))
      (h : planarGenInstLen cW isRB m +
        planarEcap m * srchBFn (planarEcap m) (planarInBits cW m) + bit < w.length),
    w[planarGenInstLen cW isRB m +
        planarEcap m * srchBFn (planarEcap m) (planarInBits cW m) + bit]'h =
      Nat.testBit thr bit

/-- Stages 1–4 evaluation: computes `ori` on `[L, L + Ecap)` and primal component reachability on
`[L + Ecap, L + Ecap + V * V)` while preserving raw input `[0, L)`. -/
theorem planar_stages14_eval {cW : ℕ} {isRB : Bool} {m : ℕ}
    {P : SimplePlanarGraph m} {isRed : Fin P.graph.edges.length → Bool} {kRed : Fin (m + 1)}
    {W : Fin (planarEcap m) → ℕ} {thr : ℕ} {w : List Bool}
    (hw : ValidPlanarQueryWord cW isRB m P isRed kRed W thr w) :
    let L := w.length
    let Wtot := plWtot cW isRB L
    let x0 : Fin Wtot → Bool := fun r => if h : r.val < L then w[r.val]'h else false
    let x1 := ((plS1Uniform cW isRB).block L).eval x0
    let x2 := ((plS2Uniform cW isRB).block L).eval x1
    let x3a := ((plS3aUniform cW isRB).block L).eval x2
    let x3b := ((plS3bUniform cW isRB).block L).eval x3a
    let x4 := ((plS4Uniform cW isRB).block L).eval x3b
    plML cW isRB L = m ∧
    (∀ (i : Fin L) (hi : i.val < Wtot), x4 ⟨i.val, hi⟩ = w[i.val]'i.isLt) ∧
    (∀ (e : Fin P.graph.edges.length) (he : L + e.val < Wtot),
      x4 ⟨L + e.val, he⟩ = kasteleynOriOfForest P (detBfsDualSpanningForest P) e) ∧
    (∀ (u v : Fin (2 * m)) (huv : L + planarEcap m + (u.val * (2 * m) + v.val) < Wtot),
      x4 ⟨L + planarEcap m + (u.val * (2 * m) + v.val), huv⟩ =
        let _ := Classical.propDecidable
        decide (RotationCertificate.SameComponent P.graph u.val v.val)) := by
  classical
  intro L Wtot x0 x1 x2 x3a x3b x4
  have hmL : plML cW isRB L = m := by
    dsimp only [plML_eq]; dsimp only [L]; rw [hw.hlen, ← planarQLen0_of_pos cW isRB hw.hm]
    exact strictMonoFloor_self (planarQLen0_strictMono cW isRB) (planarQLen0_zero cW isRB) m
  have hVL : plVL cW isRB L = 2 * m := by dsimp only [plVL_eq, planarV_eq]; rw [hmL]
  have hEL : plEcapL cW isRB L = planarEcap m := by dsimp only [plEcapL_eq]; rw [hmL]
  have hDL : plDkasL cW isRB L = kasD (planarEcap m) := by dsimp only [plDkasL_eq]; rw [hEL]
  have hW_all := plWtot_all_bounds cW isRB L
  have hKas : L + kasWidth (planarEcap m) ≤ Wtot := by
    have := hW_all.1; dsimp only [plKasEnd_eq] at this; rwa [hEL] at this
  have hS3a : L + planarEcap m + planarEcap m * (2 * m) * (2 * m) ≤ Wtot := by
    have := hW_all.2.1; dsimp only [plS3aEnd_eq] at this; rwa [hEL, hVL] at this
  have hS3b : L + planarEcap m + boolImmWidth (2 * m) (plLreachL cW isRB L) ≤ Wtot := by
    have := hW_all.2.2.1; dsimp only [plS3bEnd_eq] at this; rwa [hEL, hVL] at this
  have hVpos : 0 < 2 * m := by have := hw.hm; omega
  have hDpos : 0 < kasD (planarEcap m) := by
    dsimp only [kasD_eq]; dsimp only [planarEcap_eq]; have := hw.hm; positivity
  have hE_le : P.graph.edges.length ≤ planarEcap m := P.edges_length_le_ecap
  have hL_ge_inst : planarInstLen cW m ≤ L := by
    dsimp only [L]; rw [hw.hlen]
    dsimp only [planarQueryLen_eq, planarGenInstLen_eq, planarRBInstLen_eq]; split_ifs <;> omega
  -- Stage 1: `x1` preserves `[0, L)` and encodes `EncodesPlanarFaceNext` at `[L, L + kasWidth)`.
  have hx1_in : ∀ (i : Fin L) (hi : i.val < Wtot), x1 ⟨i.val, hi⟩ = w[i.val]'i.isLt :=
    fun i hi => by
    change (LayeredBlock.routeLayer Wtot (plS1Src cW isRB L) (fun _ => false)).eval x0 ⟨i.val, hi⟩ =
      _
    rw [LayeredBlock.eval_routeLayer]
    dsimp only [plS1Src_eq]; simp [i.isLt, hi, x0]
  have hx1_kas : EncodesPlanarFaceNext P hE_le (fun j : Fin (kasWidth (planarEcap m)) =>
      x1 ⟨L + j.val, lt_of_lt_of_le (by omega) hKas⟩) := by
    constructor
    · intro d d' hlt
      set rel := d.val * kasD (planarEcap m) + d'.val
      change (LayeredBlock.routeLayer Wtot (plS1Src cW isRB L) (fun _ => false)).eval x0
        ⟨L + rel, _⟩ = _
      rw [LayeredBlock.eval_routeLayer]
      have hrel_lt : rel < kasD (planarEcap m) * kasD (planarEcap m) := by
        have h1 := Nat.mul_le_mul_right (kasD (planarEcap m)) d.isLt
        rw [Nat.succ_mul] at h1; omega
      have hgeL : ¬ L + rel < L := by omega
      have hltD2 : L + rel < L + plDkasL cW isRB L * plDkasL cW isRB L := by rw [hDL]; omega
      dsimp only [plS1Src_eq]
      rw [ite_eq_right hgeL, ite_eq_left hltD2, hEL, hVL, Nat.add_sub_cancel_left]
      set src := planarEcap m + planarEcap m * (2 * m) + planarEcap m * (2 * m) + rel
      have hsrc_L : src < L := by
        have hL' := hL_ge_inst
        dsimp only [planarInstLen_eq, planarV_eq] at hL'
        dsimp only [src]; omega
      have hsrc_W : src < Wtot := lt_of_lt_of_le (by omega) hKas
      dsimp only [x0]
      rw [dite_eq_left hsrc_W, dite_eq_left hsrc_L]
      exact hw.hface d d' hsrc_L
    · intro e hlt
      change (LayeredBlock.routeLayer Wtot (plS1Src cW isRB L) (fun _ => false)).eval x0
        ⟨L + (kasOffPres (planarEcap m) + e.val), _⟩ = _
      rw [LayeredBlock.eval_routeLayer]
      have hgeL : ¬ L + (kasOffPres (planarEcap m) + e.val) < L := by omega
      have hgeD2 : ¬ L + (kasOffPres (planarEcap m) + e.val) <
          L + plDkasL cW isRB L * plDkasL cW isRB L := by
        rw [hDL]; dsimp only [kasOffPres_eq]; omega
      have hltE : L + (kasOffPres (planarEcap m) + e.val) <
          L + plDkasL cW isRB L * plDkasL cW isRB L + plEcapL cW isRB L := by
        rw [hDL, hEL]; dsimp only [kasOffPres_eq]; omega
      dsimp only [plS1Src_eq]
      rw [ite_eq_right hgeL, ite_eq_right hgeD2, ite_eq_left hltE, hDL]
      have hsub : L + (kasOffPres (planarEcap m) + e.val) -
          (L + kasD (planarEcap m) * kasD (planarEcap m)) = e.val := by
        dsimp only [kasOffPres_eq]; omega
      rw [hsub]
      have heL : e.val < L := by
        have hL' := hL_ge_inst
        dsimp only [planarInstLen_eq] at hL'; omega
      have heW : e.val < Wtot := lt_of_lt_of_le (by omega) hKas
      dsimp only [x0]
      rw [dite_eq_left heW, dite_eq_left heL]
      exact hw.hpres e heL
  -- Stage 2: `x2` preserves `[0, L)` and puts `ori e` on `[L + e]`.
  have hx2_in : ∀ (i : Fin L) (hi : i.val < Wtot), x2 ⟨i.val, hi⟩ = w[i.val]'i.isLt :=
    fun i hi => by
    have hi_k : i.val < L + kasWidth (plEcapL cW isRB L) := by omega
    dsimp only [x2]; rw [plS2Uniform_block]
    rw [LayeredBlock.eval_padRight, dite_eq_left hi_k, LayeredBlock.eval_shift, dite_eq_left i.isLt]
    exact hx1_in i hi
  have hx2_ori : ∀ (e : Fin P.graph.edges.length) (he : L + e.val < Wtot),
      x2 ⟨L + e.val, he⟩ = kasteleynOriOfForest P (detBfsDualSpanningForest P) e := fun e he => by
    have he_kas : e.val < kasWidth (planarEcap m) := by
      have h1 := kasCarryEnd_lt_kasWimm (planarEcap m)
      have h2 := kasWimm_le_kasWidth (planarEcap m)
      dsimp only [kasCarryEnd_eq, kasOffPE_eq, kasD_eq] at h1; omega
    have hle_k : L + e.val < L + kasWidth (plEcapL cW isRB L) := by rw [hEL]; omega
    dsimp only [x2]; rw [plS2Uniform_block]
    rw [LayeredBlock.eval_padRight, dite_eq_left hle_k, LayeredBlock.eval_shift,
      dite_eq_right (by omega : ¬ L + e.val < L)]
    rw [kasteleynOriUniformBlock_block]
    have hcast : ∀ E' (hEq : E' = planarEcap m) (i : Fin (kasWidth E')) (hi : i.val = e.val),
        (kasteleynOriBlock E').eval (fun j : Fin (kasWidth E') =>
          x1 ⟨L + j.val, by
            have hj : j.val < kasWidth (planarEcap m) := hEq ▸ j.isLt
            exact lt_of_lt_of_le (by omega) hKas⟩)
          i =
        kasteleynOriOfForest P (detBfsDualSpanningForest P) e := by
      rintro _ rfl i hi
      have hieq : i = ⟨e.val, he_kas⟩ := Fin.ext hi
      rw [hieq]
      exact kasteleynOriBlock_eval P hE_le _ hx1_kas e
    exact hcast (plEcapL cW isRB L) hEL _ (by dsimp only; omega)
  -- Stage 3a: preserves `[0, L + Ecap)` and computes `endPair[e, u, v]`.
  have hx3a_pre : ∀ (i : Fin (L + planarEcap m)) (hi : i.val < Wtot),
      x3a ⟨i.val, hi⟩ = x2 ⟨i.val, hi⟩ := fun i hi => by
    change xor false (decide (plS3aTh cW isRB L i.val ≤
      ∑ src : Fin Wtot, plS3aWW cW isRB L i.val src.val * (x2 src).toNat)) = _
    have hlt : i.val < L + plEcapL cW isRB L := by rw [hEL]; exact i.isLt
    have hth : plS3aTh cW isRB L i.val = 1 := by dsimp only [plS3aTh_eq]; simp [hlt]
    have hww : ∀ src : Fin Wtot, plS3aWW cW isRB L i.val src.val = if src.val =
      i.val then 1 else 0 :=
      fun src => by dsimp only [plS3aWW_eq]; simp [hlt]
    rw [Bool.false_xor, hth]; simp_rw [hww]
    rw [pl_sum_single ⟨i.val, hi⟩ x2]; cases x2 ⟨i.val, hi⟩ <;> rfl
  have hx3a_pair : ∀ (e : Fin (planarEcap m)) (u v : Fin (2 * m))
      (hdst : L + planarEcap m + ((e.val * (2 * m) + u.val) * (2 * m) + v.val) < Wtot),
      x3a ⟨L + planarEcap m + ((e.val * (2 * m) + u.val) * (2 * m) + v.val), hdst⟩ =
        decide (∃ he : e.val < P.graph.edges.length,
          (P.graph.edges[e.val]'he).1 = u.val ∧ (P.graph.edges[e.val]'he).2 = v.val) := by
    intro e u v hdst
    set rel := (e.val * (2 * m) + u.val) * (2 * m) + v.val
    set dst := L + planarEcap m + rel
    have hrel_lt : rel < planarEcap m * (2 * m) * (2 * m) := by
      have h1 : e.val * (2 * m) + u.val + 1 ≤ planarEcap m * (2 * m) := by
        have := Nat.mul_le_mul_right (2 * m) e.isLt; rw [Nat.succ_mul] at this; omega
      have h2 := Nat.mul_le_mul_right (2 * m) h1; rw [Nat.add_mul, one_mul] at h2; omega
    have hge : ¬ dst < L + plEcapL cW isRB L := by rw [hEL]; omega
    have hlt3 : dst < plS3aEnd cW isRB L := by dsimp only [plS3aEnd_eq]; rw [hEL, hVL]; omega
    have hsub : dst - (L + plEcapL cW isRB L) = rel := by rw [hEL]; omega
    have hmodV : rel % (2 * m) = v.val := by
      unfold rel; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
    have hdivV : rel / (2 * m) = e.val * (2 * m) + u.val := by
      unfold rel; rw [mul_comm _ (2 * m), Nat.mul_add_div hVpos, Nat.div_eq_of_lt v.isLt, add_zero]
    have hmodU : (e.val * (2 * m) + u.val) % (2 * m) = u.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
    have hdivU : (e.val * (2 * m) + u.val) / (2 * m) = e.val := by
      rw [mul_comm e.val (2 * m), Nat.mul_add_div hVpos, Nat.div_eq_of_lt u.isLt, add_zero]
    change xor false (decide (plS3aTh cW isRB L dst ≤
      ∑ src : Fin Wtot, plS3aWW cW isRB L dst src.val * (x2 src).toNat)) = _
    have hth : plS3aTh cW isRB L dst = 2 := by dsimp only [plS3aTh_eq]; simp [hge, hlt3]
    set s1 := planarEcap m + e.val * (2 * m) + u.val
    set s2 := planarEcap m + planarEcap m * (2 * m) + e.val * (2 * m) + v.val
    have hww : ∀ src : Fin Wtot, plS3aWW cW isRB L dst src.val =
        if src.val = s1 ∨ src.val = s2 then 1 else 0 := fun src => by
      dsimp only [plS3aWW_eq]
      rw [ite_eq_right hge, ite_eq_left hlt3, hsub, hVL, hEL, hmodV, hdivV, hmodU, hdivU]
    rw [Bool.false_xor, hth]; simp_rw [hww]
    have hs1_L : s1 < L := by
      have h1 := Nat.mul_le_mul_right (2 * m) e.isLt; rw [Nat.succ_mul] at h1
      have hL' := hL_ge_inst; dsimp only [planarInstLen_eq, planarV_eq] at hL'
      dsimp only [s1]; omega
    have hs2_L : s2 < L := by
      have h1 := Nat.mul_le_mul_right (2 * m) e.isLt; rw [Nat.succ_mul] at h1
      have hL' := hL_ge_inst; dsimp only [planarInstLen_eq, planarV_eq] at hL'
      dsimp only [s2]; omega
    have hs1_W : s1 < Wtot := lt_of_lt_of_le (by omega) hKas
    have hs2_W : s2 < Wtot := lt_of_lt_of_le (by omega) hKas
    have hne : s1 ≠ s2 := by
      have h1 := Nat.mul_le_mul_right (2 * m) e.isLt; rw [Nat.succ_mul] at h1
      unfold s1 s2; omega
    rw [pl_sum_two (s1 := ⟨s1, hs1_W⟩) (s2 := ⟨s2, hs2_W⟩) hne x2,
      hx2_in ⟨s1, hs1_L⟩ hs1_W, hx2_in ⟨s2, hs2_L⟩ hs2_W]
    have he1 := hw.hend0 e u (by dsimp only [planarV_eq]; omega)
    have he2 := hw.hend1 e v (by dsimp only [planarV_eq]; omega)
    have hs1_eq : s1 = planarEcap m + (e.val * planarV m + u.val) := by
      unfold s1; dsimp only [planarV_eq]; omega
    have hs2_eq : s2 = planarEcap m + planarEcap m * planarV m + (e.val * planarV m + v.val) := by
      unfold s2; dsimp only [planarV_eq]; omega
    simp only [hs1_eq, hs2_eq] at he1 he2 ⊢
    rw [he1, he2]
    by_cases he : e.val < P.graph.edges.length
    · simp only [he, ↓reduceDIte, exists_true_left]
      by_cases h1 : (P.graph.edges[e.val]'he).1 = u.val <;>
        by_cases h2 : (P.graph.edges[e.val]'he).2 = v.val <;> simp [h1, h2]
    · simp [he]
  -- Stage 3b: preserves `[0, L + Ecap)` and fills `EncodesBoolBank` for `primalAdjMat P`.
  have hx3b_pre : ∀ (i : Fin (L + planarEcap m)) (hi : i.val < Wtot),
      x3b ⟨i.val, hi⟩ = x2 ⟨i.val, hi⟩ := fun i hi => by
    change xor false (decide (plS3bTh cW isRB L i.val ≤
      ∑ src : Fin Wtot, plS3bWW cW isRB L i.val src.val * (x3a src).toNat)) = _
    have hlt : i.val < L + plEcapL cW isRB L := by rw [hEL]; exact i.isLt
    have hth : plS3bTh cW isRB L i.val = 1 := by dsimp only [plS3bTh_eq]; simp [hlt]
    have hww : ∀ src : Fin Wtot, plS3bWW cW isRB L i.val src.val = if src.val =
      i.val then 1 else 0 :=
      fun src => by dsimp only [plS3bWW_eq]; simp [hlt]
    rw [Bool.false_xor, hth]; simp_rw [hww]
    rw [pl_sum_single ⟨i.val, hi⟩ x3a, hx3a_pre i hi]; cases x2 ⟨i.val, hi⟩ <;> rfl
  have hx3b_bank : EncodesBoolBank (K := 2 ^ plLreachL cW isRB L) (s := 2 * m)
      (fun _ => primalAdjMat P)
      (fun j : Fin (boolImmWidth (2 * m) (plLreachL cW isRB L)) =>
        x3b ⟨L + planarEcap m + j.val, lt_of_lt_of_le (by omega) hS3b⟩) := by
    intro q u v hwj
    set rel := boolMatWire (2 * m) q.val u.val v.val
    set dst := L + planarEcap m + rel
    have hrel_eq : rel = (q.val * (2 * m) + u.val) * (2 * m) + v.val := rfl
    have hrel_lt : rel < 2 ^ plLreachL cW isRB L * (2 * m) * (2 * m) := by
      have h1 : q.val * (2 * m) + u.val + 1 ≤ 2 ^ plLreachL cW isRB L * (2 * m) := by
        have := Nat.mul_le_mul_right (2 * m) q.isLt; rw [Nat.succ_mul] at this; omega
      have h2 := Nat.mul_le_mul_right (2 * m) h1; rw [Nat.add_mul, one_mul] at h2; omega
    have hge : ¬ dst < L + plEcapL cW isRB L := by rw [hEL]; omega
    have hltLim : dst < L + plEcapL cW isRB L +
        2 ^ plLreachL cW isRB L * plVL cW isRB L * plVL cW isRB L := by rw [hEL, hVL]; omega
    have hsub : dst - (L + plEcapL cW isRB L) = rel := by rw [hEL]; omega
    have hmodV : rel % (2 * m) = v.val := by
      rw [hrel_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
    have hdivV : rel / (2 * m) = q.val * (2 * m) + u.val := by
      rw [hrel_eq, mul_comm _ (2 * m), Nat.mul_add_div hVpos, Nat.div_eq_of_lt v.isLt, add_zero]
    have hmodU : (rel / (2 * m)) % (2 * m) = u.val := by
      rw [hdivV, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
    change xor false (decide (plS3bTh cW isRB L dst ≤
      ∑ src : Fin Wtot, plS3bWW cW isRB L dst src.val * (x3a src).toNat)) = primalAdjMat P u v
    rw [Bool.false_xor]
    by_cases huv : u = v
    · subst huv
      have hth : plS3bTh cW isRB L dst = 0 := by
        dsimp only [plS3bTh_eq]
        rw [ite_eq_right hge, ite_eq_left hltLim, hsub, hVL, hmodV, hmodU]; simp
      rw [hth]; simp [primalAdjMat]
    · have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have hth : plS3bTh cW isRB L dst = 1 := by
        dsimp only [plS3bTh_eq]
        rw [ite_eq_right hge, ite_eq_left hltLim, hsub, hVL, hmodV, hmodU]; simp [huv']
      have hww : ∀ src : Fin Wtot, plS3bWW cW isRB L dst src.val =
          if (L + planarEcap m ≤ src.val ∧ src.val < plS3aEnd cW isRB L) ∧
              (((src.val - (L + planarEcap m)) / (2 * m) % (2 * m) = u.val ∧
                (src.val - (L + planarEcap m)) % (2 * m) = v.val) ∨
               ((src.val - (L + planarEcap m)) / (2 * m) % (2 * m) = v.val ∧
                (src.val - (L + planarEcap m)) % (2 * m) = u.val))
          then 1 else 0 := fun src => by
        dsimp only [plS3bWW_eq]
        rw [ite_eq_right hge, ite_eq_left hltLim, hsub, hVL, hEL, hmodV, hmodU]
        simp only [huv', ne_eq, not_false_eq_true, true_and]
        by_cases h1 : L + planarEcap m ≤ src.val ∧ src.val < plS3aEnd cW isRB L <;> simp [h1]
      rw [hth]; simp_rw [hww]; rw [pl_sum_ite_one_eq_card]
      unfold primalAdjMat; simp only [huv, false_or]
      refine decide_eq_decide.mpr ?_
      rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
      constructor
      · rintro ⟨src, hsrc⟩
        obtain ⟨_, ⟨⟨hlo, hhi⟩, hmatch⟩, hx⟩ := Finset.mem_filter.mp hsrc
        set srel := src.val - (L + planarEcap m)
        have hsrel_lt : srel < planarEcap m * (2 * m) * (2 * m) := by
          unfold srel; dsimp only [plS3aEnd_eq] at hhi; rw [hEL, hVL] at hhi; omega
        have hq1_lt : srel / (2 * m) < planarEcap m * (2 * m) :=
          Nat.div_lt_of_lt_mul (mul_comm _ (2 * m) ▸ hsrel_lt)
        have he_lt : (srel / (2 * m)) / (2 * m) < planarEcap m :=
          Nat.div_lt_of_lt_mul (mul_comm _ (2 * m) ▸ hq1_lt)
        let e : Fin (planarEcap m) := ⟨(srel / (2 * m)) / (2 * m), he_lt⟩
        rcases hmatch with ⟨hsu, hsv⟩ | ⟨hsu, hsv⟩
        · have hsrel_eq : srel = (e.val * (2 * m) + u.val) * (2 * m) + v.val := by
            have e1 := Nat.div_add_mod srel (2 * m)
            have e2 := Nat.div_add_mod (srel / (2 * m)) (2 * m)
            dsimp only [e]; rw [hsu, mul_comm (2 * m)] at e2; rw [hsv, mul_comm (2 * m)] at e1
            have hmul := congrArg (· * (2 * m)) e2
            rw [← hmul] at e1; exact e1.symm
          have hs_W : L + planarEcap m + ((e.val * (2 * m) + u.val) * (2 * m) + v.val) < Wtot := by
            dsimp only [srel] at hsrel_eq; omega
          have hseq : src = ⟨L + planarEcap m + ((e.val * (2 * m) + u.val) * (2 * m) + v.val),
              hs_W⟩ := Fin.ext (by dsimp only [srel] at hsrel_eq ⊢; omega)
          rw [hseq, hx3a_pair e u v hs_W] at hx
          obtain ⟨he, h1, h2⟩ := of_decide_eq_true hx
          exact ⟨⟨e.val, he⟩, Or.inl ⟨h1, h2⟩⟩
        · have hsrel_eq : srel = (e.val * (2 * m) + v.val) * (2 * m) + u.val := by
            have e1 := Nat.div_add_mod srel (2 * m)
            have e2 := Nat.div_add_mod (srel / (2 * m)) (2 * m)
            dsimp only [e]; rw [hsu, mul_comm (2 * m)] at e2; rw [hsv, mul_comm (2 * m)] at e1
            have hmul := congrArg (· * (2 * m)) e2
            rw [← hmul] at e1; exact e1.symm
          have hs_W : L + planarEcap m + ((e.val * (2 * m) + v.val) * (2 * m) + u.val) < Wtot := by
            dsimp only [srel] at hsrel_eq; omega
          have hseq : src = ⟨L + planarEcap m + ((e.val * (2 * m) + v.val) * (2 * m) + u.val),
              hs_W⟩ := Fin.ext (by dsimp only [srel] at hsrel_eq ⊢; omega)
          rw [hseq, hx3a_pair e v u hs_W] at hx
          obtain ⟨he, h1, h2⟩ := of_decide_eq_true hx
          exact ⟨⟨e.val, he⟩, Or.inr ⟨h1, h2⟩⟩
      · rintro ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have he_ec : e.val < planarEcap m := lt_of_lt_of_le e.isLt hE_le
          set srel := (e.val * (2 * m) + u.val) * (2 * m) + v.val
          have hsrel_lt : srel < planarEcap m * (2 * m) * (2 * m) := by
            have ha : e.val * (2 * m) + u.val + 1 ≤ planarEcap m * (2 * m) := by
              have := Nat.mul_le_mul_right (2 * m) he_ec; rw [Nat.succ_mul] at this; omega
            have hb := Nat.mul_le_mul_right (2 * m) ha; rw [Nat.add_mul, one_mul] at hb; omega
          have hs_W : L + planarEcap m + srel < Wtot := lt_of_lt_of_le (by omega) hS3a
          refine ⟨⟨L + planarEcap m +
            srel, hs_W⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          · have hm1 : srel % (2 * m) = v.val := by
              unfold srel; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
            have hd1 : srel / (2 * m) = e.val * (2 * m) + u.val := by
              unfold srel; rw [mul_comm _ (2 * m), Nat.mul_add_div hVpos, Nat.div_eq_of_lt v.isLt,
                add_zero]
            have hm2 : (srel / (2 * m)) % (2 * m) = u.val := by
              rw [hd1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
            refine ⟨⟨by dsimp only; omega, by
              dsimp only [plS3aEnd_eq]; rw [hEL, hVL]; omega⟩,
              Or.inl ?_⟩
            simp [hm1, hm2]
          · rw [hx3a_pair ⟨e.val, he_ec⟩ u v hs_W]; exact decide_eq_true ⟨e.isLt, h1, h2⟩
        · have he_ec : e.val < planarEcap m := lt_of_lt_of_le e.isLt hE_le
          set srel := (e.val * (2 * m) + v.val) * (2 * m) + u.val
          have hsrel_lt : srel < planarEcap m * (2 * m) * (2 * m) := by
            have ha : e.val * (2 * m) + v.val + 1 ≤ planarEcap m * (2 * m) := by
              have := Nat.mul_le_mul_right (2 * m) he_ec; rw [Nat.succ_mul] at this; omega
            have hb := Nat.mul_le_mul_right (2 * m) ha; rw [Nat.add_mul, one_mul] at hb; omega
          have hs_W : L + planarEcap m + srel < Wtot := lt_of_lt_of_le (by omega) hS3a
          refine ⟨⟨L + planarEcap m +
            srel, hs_W⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          · have hm1 : srel % (2 * m) = u.val := by
              unfold srel; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
            have hd1 : srel / (2 * m) = e.val * (2 * m) + v.val := by
              unfold srel; rw [mul_comm _ (2 * m), Nat.mul_add_div hVpos, Nat.div_eq_of_lt u.isLt,
                add_zero]
            have hm2 : (srel / (2 * m)) % (2 * m) = v.val := by
              rw [hd1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
            refine ⟨⟨by dsimp only; omega, by
              dsimp only [plS3aEnd_eq]; rw [hEL, hVL]; omega⟩,
              Or.inr ?_⟩
            simp [hm1, hm2]
          · rw [hx3a_pair ⟨e.val, he_ec⟩ v u hs_W]; exact decide_eq_true ⟨e.isLt, h1, h2⟩
  -- Stage 4: shifted `boolImm` preserves `[0, L + Ecap)` and computes reachability!
  refine ⟨hmL, ?_, ?_, ?_⟩
  · intro i hi
    have hi_b : i.val < L + plEcapL cW isRB L +
      boolImmWidth (plVL cW isRB L) (plLreachL cW isRB L) := by
      omega
    dsimp only [x4]; rw [plS4Uniform_block]; dsimp only [UniformBlockSpec.boolImm_block]
    rw [LayeredBlock.eval_padRight, dite_eq_left hi_b, LayeredBlock.eval_shift,
      dite_eq_left (by omega : i.val < L + plEcapL cW isRB L)]
    rw [hx3b_pre ⟨i.val, by omega⟩ hi, hx2_in i hi]
  · intro e he
    have he_ec : e.val < planarEcap m := lt_of_lt_of_le e.isLt hE_le
    have hi_b : L + e.val < L + plEcapL cW isRB L +
        boolImmWidth (plVL cW isRB L) (plLreachL cW isRB L) := by rw [hEL]; omega
    have hlt_le : L + e.val < L + plEcapL cW isRB L := by rw [hEL]; omega
    dsimp only [x4]; rw [plS4Uniform_block]; dsimp only [UniformBlockSpec.boolImm_block]
    rw [LayeredBlock.eval_padRight, dite_eq_left hi_b, LayeredBlock.eval_shift,
      dite_eq_left hlt_le]
    rw [hx3b_pre ⟨L + e.val, by omega⟩ he, hx2_ori e he]
  · intro u v huv
    have hbw : boolMatWire (2 * m) 0 u.val v.val < boolImmWidth (2 * m) (plLreachL cW isRB L) :=
      boolMatWire_lt (by positivity) u.isLt v.isLt
    have hbm_eq : boolMatWire (2 * m) 0 u.val v.val = u.val * (2 * m) + v.val := by
      dsimp only [boolMatWire_eq]; simp
    have hi_b : L + planarEcap m + (u.val * (2 * m) + v.val) <
        L + plEcapL cW isRB L + boolImmWidth (plVL cW isRB L) (plLreachL cW isRB L) := by
      rw [hEL, hVL]; omega
    have hge_le : ¬ L + planarEcap m + (u.val * (2 * m) + v.val) < L + plEcapL cW isRB L := by
      rw [hEL]; omega
    dsimp only [x4]; rw [plS4Uniform_block]; dsimp only [UniformBlockSpec.boolImm_block]
    rw [LayeredBlock.eval_padRight, dite_eq_left hi_b, LayeredBlock.eval_shift,
      dite_eq_right hge_le]
    have h2m_le : 2 * m ≤ 2 ^ plLreachL cW isRB L := by
      dsimp only [plLreachL_eq]; rw [hVL]
      exact le_of_lt (lt_trans (Nat.lt_succ_self _) Nat.lt_log2_self)
    have hcast : ∀ V' (hVeq : V' = 2 * m) (i : Fin (boolImmWidth V' (plLreachL cW isRB L)))
        (hi : i.val = u.val * (2 * m) + v.val),
        (boolImmBlock V' (plLreachL cW isRB L)).eval (fun j =>
          x3b ⟨L + plEcapL cW isRB L + j.val, by
            have hj : j.val < boolImmWidth (2 * m) (plLreachL cW isRB L) := hVeq ▸ j.isLt
            rw [hEL]; exact lt_of_lt_of_le (by omega) hS3b⟩)
          i =
        decide (RotationCertificate.SameComponent P.graph u.val v.val) := by
      rintro _ rfl i hi
      have hieq : i = ⟨boolMatWire (2 * m) 0 u.val v.val, hbw⟩ := Fin.ext (hi.trans hbm_eq.symm)
      rw [hieq]
      have hfun : (fun j : Fin (boolImmWidth (2 * m) (plLreachL cW isRB L)) =>
          x3b ⟨L + plEcapL cW isRB L + j.val, by rw [hEL]; omega⟩) =
          (fun j : Fin (boolImmWidth (2 * m) (plLreachL cW isRB L)) =>
          x3b ⟨L + planarEcap m + j.val, lt_of_lt_of_le (by omega) hS3b⟩) := by
        funext j; congr 1; exact Fin.ext (by simp [hEL])
      rw [hfun, boolImmBlock_eval_prod hVpos _ _ hx3b_bank u v]
      exact Bool.eq_iff_iff.mpr
        (by rw [decide_eq_true_eq]; exact boolMatListProd_primalAdj_iff h2m_le P u v)
    exact hcast (plVL cW isRB L) hVL _ (by dsimp only; rw [hEL]; omega)

end PlanarCircuitEval

end Papers.arxiv_2512_09374
