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

public import Papers.arxiv_2512_09374.KasteleynDefs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring

/-!
# Kasteleyn Sign-Coherence Theorem

Proves that for any Kasteleyn orientation on a simple genus-zero planar graph, every alternating
even simple cycle has an odd number of forward darts, all perfect matchings contribute with the
same sign to the Pfaffian, and `pfaffian (kasteleynMatrix P ori w)` equals `± ∑ M, ∏ e ∈ M, w e`.

## Main results

* `Papers.arxiv_2512_09374.kasteleynSign_eq_of_isGraphMatching`: all matchings share one sign.
* `Papers.arxiv_2512_09374.pfaffian_kasteleynMatrix`: Kasteleyn's Pfaffian matching theorem.
-/

public section

namespace Papers.arxiv_2512_09374

open Cslib Cslib.Complexity Cslib.Complexity.Graph Equiv Equiv.Perm TauCeti

section SignCoherence

/-- Every alternating even simple cycle `C` in a Kasteleyn-oriented genus-zero simple planar graph
with a perfect matching `M` covering the exterior vertices has an odd number of forward darts. -/
private theorem odd_forward_darts_of_alternating_cycle {m k : ℕ} (P : SimplePlanarGraph m)
    (ori : Fin P.graph.edges.length → Bool) (hori : IsKasteleynOrientation P.rot ori)
    (C : EvenSimpleCycle P k) (M : PerfectMatching (Fin (2 * m))) (hM : IsGraphMatching P M)
    (hMC : ∀ j : Fin (2 * k), ∃ j' : Fin (2 * k), M.val (C.verts j) = C.verts j') :
    parityOn Finset.univ (fun j : Fin (2 * k) => dartFwd ori (C.darts j)) = true := by
  classical
  have hG := P.endpoints_declared
  let root := (C.verts C.zeroIdx).val
  let xC : Fin P.graph.edges.length → Bool :=
    fun i => decide (∃ j : Fin (2 * k), (C.darts j).1 = i)
  have hC_dart_at : ∀ a : Dart P.graph, xC a.1 = true →
      ∃ j : Fin (2 * k), a = C.darts j ∨ a = (C.darts j).reverse := by
    intro a ha
    obtain ⟨j, hj⟩ := of_decide_eq_true ha
    rcases a with ⟨ia, ba⟩
    rcases hd : C.darts j with ⟨ij, bj⟩
    have hi : ij = ia := by simpa [hd] using hj
    subst hi
    cases ba <;> cases bj
    · exact ⟨j, Or.inl hd.symm⟩
    · exact ⟨j, Or.inr (by rw [hd]; rfl)⟩
    · exact ⟨j, Or.inr (by rw [hd]; rfl)⟩
    · exact ⟨j, Or.inl hd.symm⟩
  -- `xC` is `VertexEven` because every vertex on `C` has degree 2 in `C`, and others have degree 0.
  have hve : P.graph.VertexEven xC := by
    intro v; unfold Graph.vertexParity
    by_cases hon : ∃ j : Fin (2 * k), (C.verts j).val = v
    · obtain ⟨j, rfl⟩ := hon
      let a₁ := C.darts j
      let a₂ := (C.darts (C.prevIdx j)).reverse
      have hne12 : a₁ ≠ a₂ := by
        intro h
        have h1 := congrArg (fun d : Dart P.graph => d.reverse.vertex) h
        simp only [a₁, a₂, Dart.reverse_reverse, C.dart_dst, C.dart_src] at h1
        have h2 := C.verts.injective (Fin.ext h1)
        have h3 := congrArg Fin.val h2
        dsimp only [EvenSimpleCycle.prevIdx_eq] at h3
        have hk := C.hk; have hj := j.isLt
        by_cases h0 : j.val = 0
        · rw [h0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at h3; omega
        · have hprev : (j.val + 2 * k - 1) % (2 * k) = j.val - 1 := by
            rw [show j.val + 2 * k - 1 = (j.val - 1) + 2 * k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hprev] at h3
          by_cases hlast : j.val + 1 = 2 * k
          · rw [hlast, Nat.mod_self] at h3; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
      have hsub : (∑ d : Dart P.graph, if d.vertex = (C.verts j).val then xC d.1 else 0) =
          ∑ d ∈ ({a₁, a₂} : Finset (Dart P.graph)),
            if d.vertex = (C.verts j).val then xC d.1 else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun d _ hd => ?_
        by_cases hv : d.vertex = (C.verts j).val
        · simp only [hv, ↓reduceIte]
          by_contra hnz
          have htr : xC d.1 = true := by
            cases h : xC d.1
            · exact absurd h hnz
            · rfl
          obtain ⟨j', rfl | rfl⟩ := hC_dart_at d htr
          · rw [C.dart_src] at hv
            have heq : j' = j := C.verts.injective (Fin.ext hv)
            exact hd (Finset.mem_insert.mpr (Or.inl (by simp [a₁, heq])))
          · rw [C.dart_dst] at hv
            have heq : C.nextIdx j' = j := C.verts.injective (Fin.ext hv)
            exact hd (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by
              simp [a₂, ← heq, C.prev_next]))))
        · simp [hv]
      rw [hsub, Finset.sum_pair hne12]
      have hv1 : a₁.vertex = (C.verts j).val := C.dart_src j
      have hv2 : a₂.vertex = (C.verts j).val := by
        dsimp only [a₂]; rw [C.dart_dst]; change (C.verts (C.nextIdx (C.prevIdx j))).val = _
        rw [C.next_prev]
      have hx1 : xC a₁.1 = true := decide_eq_true ⟨j, rfl⟩
      have hx2 : xC a₂.1 = true := decide_eq_true ⟨C.prevIdx j, rfl⟩
      simp [hv1, hv2, hx1, hx2]; rfl
    · push Not at hon
      refine Finset.sum_eq_zero fun d _ => ?_
      by_cases hv : d.vertex = v
      · simp only [hv, ↓reduceIte]
        by_contra hnz
        have htr : xC d.1 = true := by cases h : xC d.1 <;> simp_all
        obtain ⟨j, rfl | rfl⟩ := hC_dart_at d htr
        · exact hon j ((C.dart_src j).symm.trans hv)
        · exact hon (C.nextIdx j) ((C.dart_dst j).symm.trans hv)
      · simp [hv]
  -- Obtain face coloring `q₀` with `faceBoundary q₀ = xC`.
  obtain ⟨q₀, hq₀⟩ := (P.rot.vertexEven_iff_exists_faceColors hG P.genusZero xC).mp hve
  -- Show `q₀ (face (C.darts j))` is constant along `j`!
  have hq₀_const : ∀ j : Fin (2 * k),
      q₀ (Quotient.mk _ (C.darts j)) = q₀ (Quotient.mk _ (C.darts C.zeroIdx)) := by
    have hstep : ∀ j : Fin (2 * k),
        q₀ (Quotient.mk _ (C.darts j)) = q₀ (Quotient.mk _ (C.darts (C.prevIdx j))) := by
      intro j
      let a0 := (C.darts (C.prevIdx j)).reverse
      have ha0_v : a0.vertex = (C.verts j).val := by
        dsimp only [a0]; rw [C.dart_dst]; change (C.verts (C.nextIdx (C.prevIdx j))).val = _
        rw [C.next_prev]
      have hsc : P.rot.rotate.SameCycle a0 (C.darts j) :=
        (P.rot.sameCycle_iff _ _).mpr (ha0_v.trans (C.dart_src j).symm)
      have hne : a0 ≠ C.darts j := by
        intro h
        have h1 := congrArg (fun d : Dart P.graph => d.reverse.vertex) h
        simp only [a0, Dart.reverse_reverse, C.dart_src, C.dart_dst] at h1
        have h2 := congrArg Fin.val (C.verts.injective (Fin.ext h1))
        dsimp only [EvenSimpleCycle.prevIdx_eq] at h2
        have hk := C.hk; have hj := j.isLt
        by_cases h0 : j.val = 0
        · rw [h0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at h2; omega
        · have hprev : (j.val + 2 * k - 1) % (2 * k) = j.val - 1 := by
            rw [show j.val + 2 * k - 1 = (j.val - 1) + 2 * k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hprev] at h2
          by_cases hlast : j.val + 1 = 2 * k
          · rw [hlast, Nat.mod_self] at h2; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      have hex_t : ∃ t : ℕ, 0 < t ∧ (P.rot.rotate ^ t) a0 = C.darts j := by
        obtain ⟨z, hz⟩ := hsc
        let p := Function.minimalPeriod P.rot.rotate a0
        have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts
          (kasteleyn_perm_mem_periodicPts _ _)
        let r : ℕ := (z % (p : ℤ)).toNat
        have hr : (P.rot.rotate ^ r) a0 = C.darts j := by
          have hmod : (r : ℤ) = z % (p : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg z (Int.natCast_pos.mpr hp).ne')
          have hdiv : z = (r : ℤ) + (p : ℤ) * (z / (p : ℤ)) := by
            rw [hmod, add_comm]; exact (Int.mul_ediv_add_emod z (p : ℤ)).symm
          have hpfix : ∀ s : ℤ, (P.rot.rotate ^ ((p : ℤ) * s)) a0 = a0 := by
            intro s
            have hp1 : (P.rot.rotate ^ (p : ℤ)) a0 = a0 := by
              rw [zpow_natCast, Perm.coe_pow, Function.iterate_minimalPeriod]
            rw [zpow_mul]
            induction s using Int.induction_on with
            | zero => simp
            | succ n ih => rw [zpow_add_one, Perm.mul_apply, hp1, ih]
            | pred n ih =>
              rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, zpow_neg_one]
              have hp1_inv : ((P.rot.rotate ^ (p : ℤ))⁻¹) a0 = a0 :=
                (P.rot.rotate ^ (p : ℤ)).symm_apply_eq.mpr hp1.symm
              rw [hp1_inv, ih]
          rw [← hz]
          conv_rhs => rw [hdiv]
          rw [zpow_add, Perm.mul_apply, zpow_natCast, hpfix]
        have hrpos : 0 < r := by
          by_contra h0; have hr0 : r = 0 := by omega
          rw [hr0, pow_zero, Perm.coe_one, id_eq] at hr; exact hne hr
        exact ⟨r, hrpos, hr⟩
      let t := Nat.find hex_t
      have ht_pos : 0 < t := (Nat.find_spec hex_t).1
      have ht_eq : (P.rot.rotate ^ t) a0 = C.darts j := (Nat.find_spec hex_t).2
      have hstay : ∀ r, r < t →
        q₀ (Quotient.mk _ ((P.rot.rotate ^ r) a0)) = q₀ (Quotient.mk _ a0) := by
        intro r; induction r with
        | zero => intro _; simp
        | succ r ihr =>
          intro hrl
          rw [pow_succ', Perm.mul_apply, face_color_rotate P.rot q₀ _, hq₀]
          have hne_dj : (P.rot.rotate ^ (r + 1)) a0 ≠ C.darts j := fun h =>
            Nat.find_min hex_t hrl ⟨Nat.succ_pos r, h⟩
          have hne_a0 : (P.rot.rotate ^ (r + 1)) a0 ≠ a0 := by
            intro h
            have ht' : (P.rot.rotate ^ (t - (r + 1))) a0 = C.darts j := by
              rw [← h, ← Perm.mul_apply, ← pow_add, show t - (r + 1) + (r + 1) = t by omega, ht_eq]
            exact Nat.find_min hex_t (by omega) ⟨by omega, ht'⟩
          have hv : ((P.rot.rotate ^ (r + 1)) a0).vertex = (C.verts j).val :=
            ((P.rot.sameCycle_iff a0 _).mp ⟨((r + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩).symm.trans
              ha0_v
          have hxf : xC ((P.rot.rotate ^ (r + 1)) a0).1 = false := by
            by_contra hne_f
            obtain ⟨j', hj' | hj'⟩ := hC_dart_at _ (Bool.eq_true_of_not_eq_false hne_f)
            · rw [hj', C.dart_src] at hv
              exact hne_dj (by rw [hj', C.verts.injective (Fin.ext hv)])
            · rw [hj', C.dart_dst] at hv
              have heq : C.nextIdx j' = j := C.verts.injective (Fin.ext hv)
              exact hne_a0 (by
                rw [hj']
                change (C.darts j').reverse = (C.darts (C.prevIdx j)).reverse
                rw [← heq, C.prev_next])
          have hrot : P.rot.rotate ((P.rot.rotate ^ r) a0) = (P.rot.rotate ^ (r + 1)) a0 := by
            rw [pow_succ', Perm.mul_apply]
          rw [hrot, hxf, ihr (by omega)]; simp
      have hlast : q₀ (Quotient.mk _ (C.darts j)) = !(q₀ (Quotient.mk _ a0)) := by
        rw [← ht_eq, show t = (t - 1) + 1 by omega, pow_succ', Perm.mul_apply,
          face_color_rotate P.rot q₀ _, hq₀, ← Perm.mul_apply, ← pow_succ',
          show t - 1 + 1 = t by omega, ht_eq, hstay (t - 1) (by omega)]
        have htr : xC (C.darts j).1 = true := decide_eq_true ⟨j, rfl⟩
        change xor _ (xC (C.darts j).1) = _
        rw [htr]; cases q₀ (Quotient.mk _ a0) <;> rfl
      have hbd := P.rot.faceBoundary_dart q₀ (C.darts (C.prevIdx j))
      rw [hq₀] at hbd
      have htrp : xC (C.darts (C.prevIdx j)).1 = true := decide_eq_true ⟨C.prevIdx j, rfl⟩
      change xC (C.darts (C.prevIdx j)).1 = _ at hbd
      rw [htrp] at hbd
      rw [hlast]
      cases h1 : q₀ (Quotient.mk _ (C.darts (C.prevIdx j))) <;>
        cases h2 : q₀ (Quotient.mk _ a0)
      · rw [h1, show q₀ (Quotient.mk _ (C.darts (C.prevIdx j)).reverse) = _ from h2] at hbd
        cases hbd
      · rfl
      · rfl
      · rw [h1, show q₀ (Quotient.mk _ (C.darts (C.prevIdx j)).reverse) = _ from h2] at hbd
        cases hbd
    intro j
    suffices ∀ n (hn : n < 2 * k),
        q₀ (Quotient.mk _ (C.darts ⟨n, hn⟩)) = q₀ (Quotient.mk _ (C.darts C.zeroIdx)) from
      this j.val j.isLt
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [hstep ⟨n + 1, hn⟩]
      have hp : C.prevIdx ⟨n + 1, hn⟩ = ⟨n, by omega⟩ := by
        ext; dsimp only [EvenSimpleCycle.prevIdx_eq]; have hk := C.hk
        rw [show n + 1 + 2 * k - 1 = n + 2 * k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hp]; exact ih (by omega)
  let q : P.rot.Face → Bool := fun f =>
    if q₀ (Quotient.mk _ (C.darts C.zeroIdx)) then q₀ f else !(q₀ f)
  have hq_bd : P.rot.faceBoundary q = xC := by
    funext i; unfold RotationSystem.faceBoundary
    dsimp only [q]
    have h1 := congrFun hq₀ i
    unfold RotationSystem.faceBoundary at h1
    rw [← h1]
    cases q₀ (Quotient.mk _ (C.darts C.zeroIdx)) <;>
      cases q₀ (Quotient.mk _ (i, false)) <;> cases q₀ (Quotient.mk _ (i, true)) <;> rfl
  have hq_C : ∀ j : Fin (2 * k), q (Quotient.mk _ (C.darts j)) = true := fun j => by
    dsimp only [q]; rw [hq₀_const j]; cases q₀ (Quotient.mk _ (C.darts C.zeroIdx)) <;> rfl
  have hq_Crev : ∀ j : Fin (2 * k), q (Quotient.mk _ (C.darts j).reverse) = false := fun j => by
    have hb := P.rot.faceBoundary_dart q (C.darts j)
    rw [hq_bd] at hb
    have htr : xC (C.darts j).1 = true := decide_eq_true ⟨j, rfl⟩
    rw [htr, hq_C j] at hb
    cases h : q (Quotient.mk _ (C.darts j).reverse)
    · rfl
    · rw [h] at hb; cases hb
  -- Apply `half_euler_le` to `(C, q)` AND to `(C.reverse, !q)`!
  have hin := half_euler_le P C q hq_bd hq_C
  let q' : P.rot.Face → Bool := fun f => !(q f)
  have hC_rev_xC : (fun i => decide (∃ j : Fin (2 * k), (C.reverse.darts j).1 = i)) = xC := by
    funext i
    dsimp only [xC]
    by_cases h : ∃ j : Fin (2 * k), (C.darts j).1 = i
    · obtain ⟨j, hj⟩ := h
      have hr : ∃ j' : Fin (2 * k), (C.reverse.darts j').1 = i :=
        ⟨⟨2 * k - 1 - j.val, by have := C.hk; omega⟩, by
          change (C.darts ⟨2 * k - 1 - (2 * k - 1 - j.val), _⟩).1 = i
          have hfin : (⟨2 * k - 1 - (2 * k - 1 - j.val), by have := C.hk; omega⟩ :
              Fin (2 * k)) = j := Fin.ext (by dsimp only; have := j.isLt; omega)
          rw [hfin]; exact hj⟩
      rw [decide_eq_true hr, decide_eq_true ⟨j, hj⟩]
    · have hr : ¬ ∃ j' : Fin (2 * k), (C.reverse.darts j').1 = i := by
        rintro ⟨j', hj'⟩
        exact h ⟨⟨2 * k - 1 - j'.val, by have := C.hk; omega⟩, hj'⟩
      rw [decide_eq_false hr, decide_eq_false h]
  have hq'_bd : P.rot.faceBoundary q' =
      fun i => decide (∃ j : Fin (2 * k), (C.reverse.darts j).1 = i) := by
    rw [hC_rev_xC]; funext i; unfold RotationSystem.faceBoundary
    have h1 := congrFun hq_bd i; unfold RotationSystem.faceBoundary at h1
    dsimp only [q']; rw [← h1]
    cases q (Quotient.mk _ (i, false)) <;> cases q (Quotient.mk _ (i, true)) <;> rfl
  have hq'_C : ∀ j : Fin (2 * k), q' (Quotient.mk _ (C.reverse.darts j)) = true := fun j => by
    dsimp only [q', EvenSimpleCycle.reverse_darts]; rw [hq_Crev]; rfl
  have hout := half_euler_le P C.reverse q' hq'_bd hq'_C
  -- Notice `C.reverse.verts zeroIdx = C.verts zeroIdx`, so both halves share the same `root`!
  have hroot_rev : (C.reverse.verts C.reverse.zeroIdx).val = root := by
    dsimp only [EvenSimpleCycle.reverse_verts, EvenSimpleCycle.zeroIdx_eq, root]; simp
  let Vin := (P.graph.componentVertexSet root).filter fun v =>
    (∀ j, (C.verts j).val ≠ v) ∧ ∀ a : Dart P.graph, a.vertex = v → q (Quotient.mk _ a) = true
  let Vout := (P.graph.componentVertexSet root).filter fun v =>
    (∀ j, (C.verts j).val ≠ v) ∧ ∀ a : Dart P.graph, a.vertex = v → q (Quotient.mk _ a) = false
  let Ein := (P.graph.componentEdgeSet root).filter fun i =>
    xC i = false ∧ q (Quotient.mk _ (i, false)) = true
  let Eout := (P.graph.componentEdgeSet root).filter fun i =>
    xC i = false ∧ q (Quotient.mk _ (i, false)) = false
  let Fin_ := (P.rot.componentFaceIndices root).filter fun idx =>
    q (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx)) = true
  let Fout := (P.rot.componentFaceIndices root).filter fun idx =>
    q (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx)) = false
  have hout' : Vout.card + Fout.card ≤ Eout.card + 1 := by
    have hVout_eq : Vout =
        (P.graph.componentVertexSet (C.reverse.verts C.reverse.zeroIdx).val).filter fun v =>
        (∀ j, (C.reverse.verts j).val ≠ v) ∧
        ∀ a : Dart P.graph, a.vertex = v → q' (Quotient.mk _ a) = true := by
      rw [hroot_rev]; ext v
      simp only [Vout, Finset.mem_filter, q', Bool.not_eq_true']
      refine and_congr_right fun _ => and_congr_left fun _ => ?_
      constructor
      · intro h j; exact h _
      · intro h j
        have := h ⟨(2 * k - j.val) % (2 * k), Nat.mod_lt _ (by have := C.hk; omega)⟩
        dsimp only [EvenSimpleCycle.reverse_verts] at this
        have hfin : (⟨(2 * k - (2 * k - j.val) % (2 * k)) % (2 * k),
            Nat.mod_lt _ (by have := C.hk; omega)⟩ : Fin (2 * k)) = j := by
          ext; dsimp only; have hk := C.hk; have hj := j.isLt
          by_cases hj0 : j.val = 0
          · rw [hj0]; simp
          · have hlt1 : 2 * k - j.val < 2 * k := by omega
            rw [Nat.mod_eq_of_lt hlt1, show 2 * k - (2 * k - j.val) = j.val by omega,
              Nat.mod_eq_of_lt hj]
        change (C.verts ⟨(2 * k - (2 * k - j.val) % (2 * k)) % (2 * k), _⟩).val ≠ v at this
        rwa [hfin] at this
    have hEout_eq : Eout =
        (P.graph.componentEdgeSet (C.reverse.verts C.reverse.zeroIdx).val).filter fun i =>
        decide (∃ j : Fin (2 * k), (C.reverse.darts j).1 = i) = false ∧
        q' (Quotient.mk _ (i, false)) = true := by
      rw [hroot_rev]; ext i
      have hx := congrFun hC_rev_xC i
      simp only [Eout, Finset.mem_filter, hx, q', Bool.not_eq_true']
    have hFout_eq : Fout =
        (P.rot.componentFaceIndices (C.reverse.verts C.reverse.zeroIdx).val).filter fun idx =>
        q' (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx)) = true := by
      rw [hroot_rev]; ext idx; simp only [Fout, Finset.mem_filter, q', Bool.not_eq_true']
    rw [hVout_eq, hEout_eq, hFout_eq]; exact hout
  -- Partition `componentVertexSet`, `componentEdgeSet`, `componentFaceIndices` of component `K`!
  have hC_in_K : ∀ j : Fin (2 * k), (C.verts j).val ∈ P.graph.componentVertexSet root := by
    intro j
    have hcomp : RotationCertificate.SameComponent P.graph root (C.verts j).val := by
      suffices ∀ n (hn : n < 2 * k),
          RotationCertificate.SameComponent P.graph root (C.verts ⟨n,
            hn⟩).val from this j.val j.isLt
      intro n; induction n with
      | zero =>
        intro _
        exact RotationCertificate.SameComponent.refl (by
          have := RotationSystem.vertex_mem hG (C.darts C.zeroIdx); rwa [C.dart_src] at this)
      | succ n ih =>
        intro hn
        have hstep := RotationSystem.sameComponent_reverse hG (C.darts ⟨n, by omega⟩)
        rw [C.dart_src, C.dart_dst] at hstep
        have hfin : (⟨(n + 1) % (2 * k), Nat.mod_lt _ (by have := C.hk; omega)⟩ : Fin (2 * k)) =
            ⟨n + 1, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
        rw [hfin] at hstep
        exact (ih (by omega)).trans hstep
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (by
      have := RotationSystem.vertex_mem hG (C.darts j); rwa [C.dart_src] at this), hcomp⟩
  have hV_part : Vin.card + Vout.card + 2 * k = (P.graph.componentVertexSet root).card := by
    let VC : Finset ℕ := Finset.univ.image fun j : Fin (2 * k) => (C.verts j).val
    have hVC_card : VC.card = 2 * k := by
      rw [Finset.card_image_of_injective _ (fun a b h => C.verts.injective (Fin.ext h)),
        Finset.card_univ, Fintype.card_fin]
    have hq_const_v : ∀ v ∈ P.graph.componentVertexSet root, (∀ j, (C.verts j).val ≠ v) →
        (∀ a : Dart P.graph, a.vertex = v → q (Quotient.mk _ a) = true) ∨
        (∀ a : Dart P.graph, a.vertex = v → q (Quotient.mk _ a) = false) := by
      intro v hv hnot
      have hsc : RotationCertificate.SameComponent P.graph (C.darts C.zeroIdx).vertex v := by
        rw [C.dart_src]; exact (Finset.mem_filter.mp hv).2
      obtain ⟨a0, ha0⟩ := Dart.exists_of_sameComponent (C.darts C.zeroIdx) v hsc
      have hsame : ∀ a : Dart P.graph, a.vertex = v →
          q (Quotient.mk _ a) = q (Quotient.mk _ a0) := by
        intro a ha
        obtain ⟨z, rfl⟩ := (P.rot.sameCycle_iff a0 a).mpr (ha0.trans ha.symm)
        have hst : ∀ e : Dart P.graph, e.vertex = v →
            q (Quotient.mk _ (P.rot.rotate e)) = q (Quotient.mk _ e) := by
          intro e he
          rw [face_color_rotate P.rot q e, hq_bd]
          have hv' : (P.rot.rotate e).vertex = v := (P.rot.vertex_rotate e).trans he
          have hxf : xC (P.rot.rotate e).1 = false := by
            by_contra hne
            obtain ⟨j, hj | hj⟩ := hC_dart_at _ (Bool.eq_true_of_not_eq_false hne)
            · exact hnot j ((C.dart_src j).symm.trans (hj ▸ hv'))
            · exact hnot (C.nextIdx j) ((C.dart_dst j).symm.trans (hj ▸ hv'))
          rw [hxf]; simp
        have hvp : ∀ t : ℤ, ((P.rot.rotate ^ t) a0).vertex = v := fun t =>
          ((P.rot.sameCycle_iff a0 _).mp ⟨t, rfl⟩).symm.trans ha0
        clear ha
        induction z using Int.induction_on with
        | zero => simp
        | succ n ih => rw [add_comm (n : ℤ) 1, zpow_add, Perm.mul_apply, zpow_one, hst _ (hvp _),
          ih]
        | pred n ih =>
          rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, zpow_neg_one]
          have h1 := hst (P.rot.rotate⁻¹ ((P.rot.rotate ^ (-(n : ℤ))) a0)) (by
            have := hvp (-(n : ℤ) - 1); simpa [sub_eq_neg_add, zpow_add] using this)
          rw [kasteleyn_perm_apply_inv] at h1; rw [← h1, ih]
      cases hq0 : q (Quotient.mk _ a0)
      · exact Or.inr fun a ha => (hsame a ha).trans hq0
      · exact Or.inl fun a ha => (hsame a ha).trans hq0
    have hunion : Vin ∪ Vout ∪ VC = P.graph.componentVertexSet root := by
      ext v; simp only [Finset.mem_union, Vin, Vout, VC, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨j, rfl⟩)
        · exact h
        · exact h
        · exact hC_in_K j
      · intro hv
        by_cases hon : ∃ j, (C.verts j).val = v
        · exact Or.inr hon
        · push Not at hon
          rcases hq_const_v v hv hon with h | h
          · exact Or.inl (Or.inl ⟨hv, hon, h⟩)
          · exact Or.inl (Or.inr ⟨hv, hon, h⟩)
    have hd1 : Disjoint Vin Vout := by
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      have hsc : RotationCertificate.SameComponent P.graph (C.darts C.zeroIdx).vertex v := by
        rw [C.dart_src]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1).2
      obtain ⟨a0, ha0⟩ := Dart.exists_of_sameComponent (C.darts C.zeroIdx) v hsc
      have h1 := (Finset.mem_filter.mp hv1).2.2 a0 ha0
      have h2 := (Finset.mem_filter.mp hv2).2.2 a0 ha0
      rw [h1] at h2; cases h2
    have hd2 : Disjoint (Vin ∪ Vout) VC := by
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv2
      rcases Finset.mem_union.mp hv1 with h | h
      · exact (Finset.mem_filter.mp h).2.1 j rfl
      · exact (Finset.mem_filter.mp h).2.1 j rfl
    rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hVC_card]
  have hE_part : Ein.card + Eout.card + 2 * k = (P.graph.componentEdgeSet root).card := by
    let EC : Finset (Fin P.graph.edges.length) :=
      Finset.univ.image fun j : Fin (2 * k) => (C.darts j).1
    have hEC_card : EC.card = 2 * k := by
      rw [Finset.card_image_of_injective _ C.edge_inj, Finset.card_univ, Fintype.card_fin]
    have hunion : Ein ∪ Eout ∪ EC = P.graph.componentEdgeSet root := by
      ext i; simp only [Finset.mem_union, Ein, Eout, EC, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨j, rfl⟩)
        · exact h
        · exact h
        · have hv := hC_in_K j
          rw [← C.dart_src j] at hv
          exact (Graph.mem_componentEdgeSet_iff root hG (C.darts j).1 (C.darts j).2).mpr hv
      · intro hi
        by_cases hx : xC i = true
        · obtain ⟨j, hj⟩ := of_decide_eq_true hx
          exact Or.inr ⟨j, hj⟩
        · have hxf : xC i = false := Bool.eq_false_iff.mpr hx
          cases hq : q (Quotient.mk _ (i, false))
          · exact Or.inl (Or.inr ⟨hi, hxf, rfl⟩)
          · exact Or.inl (Or.inl ⟨hi, hxf, rfl⟩)
    have hd1 : Disjoint Ein Eout := Finset.disjoint_left.mpr fun i h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2.2; have b := (Finset.mem_filter.mp h2).2.2
      rw [a] at b; cases b
    have hd2 : Disjoint (Ein ∪ Eout) EC := Finset.disjoint_left.mpr fun i h1 h2 => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
      have htr : xC (C.darts j).1 = true := decide_eq_true ⟨j, rfl⟩
      rcases Finset.mem_union.mp h1 with h | h
      · have := (Finset.mem_filter.mp h).2.1; rw [htr] at this; cases this
      · have := (Finset.mem_filter.mp h).2.1; rw [htr] at this; cases this
    rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hEC_card]
  have hF_part : Fin_.card + Fout.card = (P.rot.componentFaceIndices root).card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := P.rot.componentFaceIndices root)
      (p := fun idx => q (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx)) = true)
    have hFout_eq : (P.rot.componentFaceIndices root).filter
        (fun idx => ¬ q (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx)) = true) = Fout := by
      ext idx; simp only [Finset.mem_filter,
        Fout]; cases q (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx)) <;> simp
    rw [hFout_eq] at h1; exact h1
  have hEulerK :=
    (P.rot.numericalGenusZero_iff_component_cards hG).mp P.genusZero (C.darts C.zeroIdx)
  rw [C.dart_src] at hEulerK
  change (P.graph.componentVertexSet root).card + (P.rot.componentFaceIndices root).card =
    (P.graph.componentEdgeSet root).card + 2 at hEulerK
  have hin' : Vin.card + Fin_.card ≤ Ein.card + 1 := hin
  have hEqIn : Vin.card + Fin_.card = Ein.card + 1 := by omega
  -- `Vin` is closed under the perfect matching `M`, hence `Even Vin.card`!
  let VinFin : Finset (Fin (2 * m)) := Finset.univ.filter fun u => u.val ∈ Vin
  have hVin_card : VinFin.card = Vin.card := by
    refine Finset.card_bij (fun u _ => u.val) (fun _ hu => (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h => Fin.ext h) (fun v hv => ?_)
    have hvlt : v < 2 * m := by
      have hm := List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      rw [P.vertices_eq, List.mem_range] at hm; exact hm
    exact ⟨⟨v, hvlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hVin_even : Even Vin.card := by
    rw [← hVin_card]
    refine M.2.even_card_of_mapsTo fun u hu => ?_
    have huv : u.val ∈ Vin := (Finset.mem_filter.mp hu).2
    have hu_notC : ∀ j, (C.verts j).val ≠ u.val := (Finset.mem_filter.mp huv).2.1
    have hu_q : ∀ a : Dart P.graph, a.vertex = u.val → q (Quotient.mk _ a) = true :=
      (Finset.mem_filter.mp huv).2.2
    obtain ⟨d, hdu, hdv⟩ := hM u
    have hMu_notC : ∀ j, (C.verts j).val ≠ (M.val u).val := by
      intro j hj
      obtain ⟨j', hj'⟩ := hMC j
      have h1 : M.val (M.val u) = C.verts j' := by rw [← Fin.ext hj]; exact hj'
      rw [M.apply_apply] at h1
      exact hu_notC j' (congrArg Fin.val h1).symm
    have hMu_comp : RotationCertificate.SameComponent P.graph root (M.val u).val := by
      have huK := (Finset.mem_filter.mp (Finset.mem_filter.mp huv).1).2
      have hrev := RotationSystem.sameComponent_reverse hG d
      rw [hdu, hdv] at hrev; exact huK.trans hrev
    have hxd : xC d.1 = false := by
      by_contra hne
      obtain ⟨j, rfl | rfl⟩ := hC_dart_at d (Bool.eq_true_of_not_eq_false hne)
      · exact hu_notC j ((C.dart_src j).symm.trans hdu)
      · exact hu_notC (C.nextIdx j) ((C.dart_dst j).symm.trans hdu)
    have hq_rev : q (Quotient.mk _ d.reverse) = true := by
      have hb := P.rot.faceBoundary_dart q d
      rw [hq_bd] at hb; rw [hxd, hu_q d hdu] at hb
      cases h : q (Quotient.mk _ d.reverse)
      · rw [h] at hb; cases hb
      · rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        (by rw [P.vertices_eq, List.mem_range]; exact (M.val u).isLt),
        hMu_comp⟩, hMu_notC, fun a ha => ?_⟩⟩
    -- All darts at `M.val u` share the `q`-color of `d.reverse`.
    obtain ⟨z, rfl⟩ := (P.rot.sameCycle_iff d.reverse a).mpr (hdv.trans ha.symm)
    have hst : ∀ e : Dart P.graph, e.vertex = (M.val u).val →
        q (Quotient.mk _ (P.rot.rotate e)) = q (Quotient.mk _ e) := by
      intro e he
      rw [face_color_rotate P.rot q e, hq_bd]
      have hv' : (P.rot.rotate e).vertex = (M.val u).val := (P.rot.vertex_rotate e).trans he
      have hxf : xC (P.rot.rotate e).1 = false := by
        by_contra hne
        obtain ⟨j, hj | hj⟩ := hC_dart_at _ (Bool.eq_true_of_not_eq_false hne)
        · exact hMu_notC j ((C.dart_src j).symm.trans (hj ▸ hv'))
        · exact hMu_notC (C.nextIdx j) ((C.dart_dst j).symm.trans (hj ▸ hv'))
      rw [hxf]; simp
    have hvp : ∀ t : ℤ, ((P.rot.rotate ^ t) d.reverse).vertex = (M.val u).val := fun t =>
      ((P.rot.sameCycle_iff d.reverse _).mp ⟨t, rfl⟩).symm.trans hdv
    clear ha
    induction z using Int.induction_on with
    | zero => simpa using hq_rev
    | succ n ih => rw [add_comm (n : ℤ) 1, zpow_add, Perm.mul_apply, zpow_one, hst _ (hvp _), ih]
    | pred n ih =>
      rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, zpow_neg_one]
      have h1 := hst (P.rot.rotate⁻¹ ((P.rot.rotate ^ (-(n : ℤ))) d.reverse)) (by
        have := hvp (-(n : ℤ) - 1); simpa [sub_eq_neg_add, zpow_add] using this)
      rw [kasteleyn_perm_apply_inv] at h1; rw [← h1, ih]
  have hnat_bool : ∀ n : ℕ, (n : Bool) = decide (n % 2 = 1) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.cast_succ, ih, Bool.add_eq_xor]
      have h1 : (1 : Bool) = true := rfl
      rw [h1]
      by_cases hm : n % 2 = 1
      · rw [show (n + 1) % 2 = 0 by omega, decide_eq_true hm]; rfl
      · rw [show (n + 1) % 2 = 1 by omega, decide_eq_false hm]; rfl
  -- XOR-sum `faceOrientParity P.rot ori f = true` over all `f ∈ Fin_`!
  have hsum_faces : (∑ idx ∈ Fin_, faceOrientParity P.rot ori
      (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx))) = decide (Fin_.card % 2 = 1) := by
    have hall : ∀ idx ∈ Fin_, faceOrientParity P.rot ori
        (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx)) = true := fun idx _ => hori _
    rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
    change (Fin_.card : Bool) * 1 = decide (Fin_.card % 2 = 1)
    rw [mul_one]; exact hnat_bool Fin_.card
  -- Express the same sum over darts `{a ∈ Kdarts | q (face a) = true}`.
  let Dq : Finset (Dart P.graph) :=
    (Finset.univ.filter fun a : Dart P.graph =>
      RotationCertificate.SameComponent P.graph root a.vertex ∧ q (Quotient.mk _ a) = true)
  have hsum_darts : (∑ idx ∈ Fin_, faceOrientParity P.rot ori
      (Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx))) = ∑ a ∈ Dq, dartFwd ori a := by
    have hbi : Dq = Fin_.biUnion fun idx =>
        Finset.univ.filter fun a : Dart P.graph =>
          (Quotient.mk _ a : P.rot.Face) = Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx) := by
      ext a
      simp only [Dq, Fin_, RotationSystem.componentFaceIndices, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨haK, hqa⟩
        obtain ⟨e, he_idx, hsc, hrep⟩ := P.rot.faceId_spec a
        let idx : Fin (2 * P.graph.edges.length) := ⟨P.rot.faceId a, P.rot.faceId_lt a⟩
        have heq_e : (Dart.indexEquiv P.graph).symm idx = e := by
          apply (Dart.indexEquiv P.graph).injective
          rw [Equiv.apply_symm_apply]; exact Fin.ext he_idx.symm
        refine ⟨idx, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [heq_e]; exact haK.trans (P.rot.sameComponent_of_sameFace hG hsc)
        · rw [heq_e]; exact hrep
        · rw [heq_e, Quotient.sound hsc.symm]; exact hqa
        · rw [heq_e]; exact Quotient.sound hsc
      · rintro ⟨idx, ⟨⟨hcomp, _⟩, hqidx⟩, hface⟩
        have hsc : P.rot.faceNext.SameCycle a ((Dart.indexEquiv P.graph).symm idx) :=
          Quotient.exact hface
        exact ⟨hcomp.trans (P.rot.sameComponent_of_sameFace hG hsc).symm,
          by rw [hface]; exact hqidx⟩
    have hdisj : Set.PairwiseDisjoint (Fin_ : Set (Fin (2 * P.graph.edges.length)))
        (fun idx => Finset.univ.filter fun a : Dart P.graph =>
          (Quotient.mk _ a : P.rot.Face) = Quotient.mk _ ((Dart.indexEquiv P.graph).symm idx)) := by
      intro idx₁ h₁ idx₂ h₂ hne
      refine Finset.disjoint_left.mpr fun a ha₁ ha₂ => hne ?_
      have hrep₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.2
      have hrep₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.2
      have hsc : P.rot.faceNext.SameCycle ((Dart.indexEquiv P.graph).symm idx₁)
          ((Dart.indexEquiv P.graph).symm idx₂) :=
        (Quotient.exact ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2))
      have heq := (P.rot.existsUnique_faceRepresentative _).unique ⟨.rfl, hrep₁⟩ ⟨hsc, hrep₂⟩
      exact (Dart.indexEquiv P.graph).symm.injective heq
    rw [hbi, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [faceOrientParity_eq, parityOn_eq_sum]
    congr 1; exact Finset.filter_congr_decidable ..
  -- Split `Dq` into `Ein` dart pairs (contributing `Ein.card mod 2`) and `C` forward darts!
  let DqC : Finset (Dart P.graph) := Finset.univ.image C.darts
  let DqE : Finset (Dart P.graph) := Ein.biUnion fun i => {(i, false), (i, true)}
  have hDq_eq : Dq = DqE ∪ DqC := by
    ext a
    simp only [Dq, DqE, DqC, Ein, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, true_and]
    constructor
    · rintro ⟨haK, hqa⟩
      by_cases hx : xC a.1 = true
      · obtain ⟨j, rfl | rfl⟩ := hC_dart_at a hx
        · exact Or.inr ⟨j, rfl⟩
        · rw [hq_Crev j] at hqa; cases hqa
      · have hxf : xC a.1 = false := Bool.eq_false_iff.mpr hx
        have hq0 : q (Quotient.mk _ (a.1, false)) = true := by
          rcases a with ⟨i, b⟩
          cases b
          · exact hqa
          · have hb := P.rot.faceBoundary_dart q (i, true)
            rw [hq_bd] at hb; change xC i = _ at hb; rw [hxf, hqa] at hb
            have hrev : Dart.reverse (G := P.graph) (i, true) = (i, false) := rfl
            rw [hrev] at hb
            cases h : q (Quotient.mk _ (i, false))
            · rw [h] at hb; cases hb
            · rfl
        refine Or.inl ⟨a.1, ⟨(Graph.mem_componentEdgeSet_iff root hG a.1 a.2).mpr
          ((Graph.mem_componentVertexSet_dart root hG a).mpr haK), hxf, hq0⟩, ?_⟩
        rcases a with ⟨i, b⟩; cases b <;> simp
    · rintro (⟨i, ⟨hi, hxf, hq0⟩, rfl | rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨(Graph.mem_componentVertexSet_dart root hG (i, false)).mp
          ((Graph.mem_componentEdgeSet_iff root hG i false).mp hi), hq0⟩
      · have hq1 : q (Quotient.mk _ (i, true)) = true := by
          have hb := P.rot.faceBoundary_dart q (i, false)
          rw [hq_bd] at hb; change xC i = _ at hb; rw [hxf, hq0] at hb
          have hrev : Dart.reverse (G := P.graph) (i, false) = (i, true) := rfl
          rw [hrev] at hb
          cases h : q (Quotient.mk _ (i, true))
          · rw [h] at hb; cases hb
          · rfl
        exact ⟨(Graph.mem_componentVertexSet_dart root hG (i, true)).mp
          ((Graph.mem_componentEdgeSet_iff root hG i true).mp hi), hq1⟩
      · exact ⟨by
          have hv := hC_in_K j; rw [← C.dart_src j] at hv
          exact (Finset.mem_filter.mp hv).2, hq_C j⟩
  have hDq_disj : Disjoint DqE DqC := Finset.disjoint_left.mpr fun a ha1 ha2 => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha2
    obtain ⟨i, hi, hae⟩ := Finset.mem_biUnion.mp ha1
    have hxf := (Finset.mem_filter.mp hi).2.1
    have hi_eq : (C.darts j).1 = i := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hae
      rcases hae with h | h <;> rw [h]
    have htr : xC i = true := decide_eq_true ⟨j, hi_eq⟩
    rw [htr] at hxf; cases hxf
  have hsum_DqE : (∑ a ∈ DqE, dartFwd ori a) = decide (Ein.card % 2 = 1) := by
    have hpw : Set.PairwiseDisjoint (Ein : Set (Fin P.graph.edges.length))
        (fun i => ({(i, false), (i, true)} : Finset (Dart P.graph))) := by
      intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun a h1 h2 => hne ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        exact congrArg Prod.fst h
    rw [Finset.sum_biUnion hpw]
    have hpair : ∀ i ∈ Ein, (∑ a ∈ ({(i, false), (i, true)} : Finset (Dart P.graph)),
        dartFwd ori a) = true := fun i _ => by
      rw [Finset.sum_pair (by intro h; cases congrArg Prod.snd h), Bool.add_eq_xor]
      dsimp only [dartFwd_eq]; cases ori i <;> rfl
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul]
    change (Ein.card : Bool) * 1 = decide (Ein.card % 2 = 1)
    rw [mul_one]; exact hnat_bool Ein.card
  have hsum_DqC : (∑ a ∈ DqC, dartFwd ori a) =
      parityOn Finset.univ (fun j : Fin (2 * k) => dartFwd ori (C.darts j)) := by
    rw [parityOn_eq_sum]
    refine Finset.sum_image fun j₁ _ j₂ _ h => C.edge_inj (congrArg Prod.fst h)
  rw [hDq_eq, Finset.sum_union hDq_disj, hsum_DqE, hsum_DqC, hsum_faces] at hsum_darts
  rw [Bool.add_eq_xor] at hsum_darts
  obtain ⟨r, hr⟩ := hVin_even
  have hpar : Fin_.card % 2 ≠ Ein.card % 2 := by omega
  cases hF : Fin_.card % 2 == 1 <;> cases hE : Ein.card % 2 == 1 <;>
    cases hp : parityOn Finset.univ (fun j : Fin (2 * k) => dartFwd ori (C.darts j))
  all_goals first
    | rfl
    | simp_all

/-- **Kasteleyn Sign-Coherence Theorem**: under any Kasteleyn orientation `ori`, every two perfect
matchings supported on `P` have the exact same Kasteleyn sign. -/
theorem kasteleynSign_eq_of_isGraphMatching {m : ℕ} (P : SimplePlanarGraph m)
    (ori : Fin P.graph.edges.length → Bool) (hori : IsKasteleynOrientation P.rot ori)
    {M₁ M₂ : PerfectMatching (Fin (2 * m))} (hM₁ : IsGraphMatching P M₁)
    (hM₂ : IsGraphMatching P M₂) :
    kasteleynSign P ori M₁ = kasteleynSign P ori M₂ := by
  classical
  -- Strong induction on the number of vertices where `M₁` and `M₂` disagree.
  suffices h : ∀ d (M₁ : PerfectMatching (Fin (2 * m))),
      (Finset.univ.filter fun u => M₁.val u ≠ M₂.val u).card = d →
      IsGraphMatching P M₁ → kasteleynSign P ori M₁ = kasteleynSign P ori M₂ from
    h _ M₁ rfl hM₁
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro M₁ hd hM₁
    by_cases h0 : d = 0
    · have heq : M₁ = M₂ := PerfectMatching.ext fun u => by
        by_contra hne
        have hpos : 0 < (Finset.univ.filter fun x => M₁.val x ≠ M₂.val x).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        omega
      rw [heq]
    · have hne : (Finset.univ.filter fun x => M₁.val x ≠ M₂.val x).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨v₀, hv₀⟩ := hne
      have hv₀_ne : M₁.val v₀ ≠ M₂.val v₀ := (Finset.mem_filter.mp hv₀).2
      -- Build the alternating simple cycle `C` starting at `v₀` under `(M₁, M₂)`.
      let g : Perm (Fin (2 * m)) := M₂.val * M₁.val
      let k : ℕ := Function.minimalPeriod g v₀
      have hk_pos : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts
        (kasteleyn_perm_mem_periodicPts g v₀)
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        have hfix : g v₀ = v₀ := by
          simpa [k, hk1] using Function.iterate_minimalPeriod (f := g) (x := v₀)
        have h1 : M₂.val (M₁.val v₀) = v₀ := hfix
        exact hv₀_ne (M₂.apply_eq_of_apply_eq h1).symm
      -- Vertices of the alternating cycle: `verts (2j) = (g^j) v₀`, `verts (2j+1) = M₁ ((g^j) v₀)`.
      let vFun (i : Fin (2 * k)) : Fin (2 * m) :=
        if i.val % 2 = 0 then (g ^ (i.val / 2)) v₀ else M₁.val ((g ^ (i.val / 2)) v₀)
      have hv_inj : Function.Injective vFun := by
        intro i₁ i₂ heq
        dsimp only [vFun] at heq
        by_cases h1 : i₁.val % 2 = 0 <;> by_cases h2 : i₂.val % 2 = 0
        · simp only [h1, h2, ↓reduceIte] at heq
          simp only [Perm.coe_pow] at heq
          have hd := Function.iterate_injOn_Iio_minimalPeriod
            (show i₁.val / 2 < k by omega) (show i₂.val / 2 < k by omega) heq
          ext; omega
        · simp only [h1, h2, ↓reduceIte] at heq
          exfalso
          have hsc : g.SameCycle v₀ (M₁.val v₀) := by
            have hsc1 : g.SameCycle v₀ ((g ^ (i₁.val / 2)) v₀) :=
              ⟨((i₁.val / 2 : ℕ) : ℤ), by rw [zpow_natCast]⟩
            have hsc2a : g.SameCycle v₀ ((g ^ (i₂.val / 2)) v₀) :=
              ⟨((i₂.val / 2 : ℕ) : ℤ), by rw [zpow_natCast]⟩
            have hsc3 : g.SameCycle (M₁.val ((g ^ (i₂.val / 2)) v₀)) (M₁.val v₀) :=
              (M₂.2.involutive.sameCycle_apply_apply_iff M₁.2.involutive).mpr hsc2a.symm
            exact hsc1.trans (heq ▸ hsc3)
          exact M₂.2.not_sameCycle_self_apply M₁.2 v₀ hsc
        · simp only [h1, h2, ↓reduceIte] at heq
          exfalso
          have hsc : g.SameCycle v₀ (M₁.val v₀) := by
            have hsc1 : g.SameCycle v₀ ((g ^ (i₂.val / 2)) v₀) :=
              ⟨((i₂.val / 2 : ℕ) : ℤ), by rw [zpow_natCast]⟩
            have hsc2a : g.SameCycle v₀ ((g ^ (i₁.val / 2)) v₀) :=
              ⟨((i₁.val / 2 : ℕ) : ℤ), by rw [zpow_natCast]⟩
            have hsc3 : g.SameCycle (M₁.val ((g ^ (i₁.val / 2)) v₀)) (M₁.val v₀) :=
              (M₂.2.involutive.sameCycle_apply_apply_iff M₁.2.involutive).mpr hsc2a.symm
            exact hsc1.trans (heq.symm ▸ hsc3)
          exact M₂.2.not_sameCycle_self_apply M₁.2 v₀ hsc
        · simp only [h1, h2, ↓reduceIte] at heq
          have heq' := M₁.val.injective heq
          simp only [Perm.coe_pow] at heq'
          have hd := Function.iterate_injOn_Iio_minimalPeriod
            (show i₁.val / 2 < k by omega) (show i₂.val / 2 < k by omega) heq'
          ext; omega
      have hv_step : ∀ j : Fin (2 * k),
          let j' : Fin (2 * k) := ⟨(j.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
          if j.val % 2 = 0 then M₁.val (vFun j) = vFun j' else M₂.val (vFun j) = vFun j' := by
        intro j j'
        by_cases hj : j.val % 2 = 0
        · simp only [hj, ↓reduceIte, vFun, j']
          have hlt : j.val + 1 < 2 * k := by omega
          have hmod : (j.val + 1) % (2 * k) = j.val + 1 := Nat.mod_eq_of_lt hlt
          have hodd : ¬ (j.val + 1) % 2 = 0 := by omega
          have hdiv : (j.val + 1) / 2 = j.val / 2 := by omega
          simp [hmod, hodd, hdiv]
        · simp only [hj, ↓reduceIte, vFun, j']
          by_cases hlast : j.val + 1 = 2 * k
          · have hmod : (j.val + 1) % (2 * k) = 0 := by rw [hlast, Nat.mod_self]
            have hdiv : j.val / 2 + 1 = k := by omega
            simp only [hmod, Nat.zero_mod, ↓reduceIte, Nat.zero_div, pow_zero, Perm.coe_one, id_eq]
            have hg1 : M₂.val (M₁.val ((g ^ (j.val / 2)) v₀)) = (g ^ (j.val / 2 + 1)) v₀ := by
              rw [pow_succ', Perm.mul_apply]; rfl
            rw [hg1, hdiv, Perm.coe_pow, Function.iterate_minimalPeriod]
          · have hlt : j.val + 1 < 2 * k := by omega
            have hmod : (j.val + 1) % (2 * k) = j.val + 1 := Nat.mod_eq_of_lt hlt
            have hev : (j.val + 1) % 2 = 0 := by omega
            have hdiv : (j.val + 1) / 2 = j.val / 2 + 1 := by omega
            simp only [hmod, hev, ↓reduceIte, hdiv]
            rw [pow_succ', Perm.mul_apply]; rfl
      have hdart_ex : ∀ j : Fin (2 * k), ∃ e : Dart P.graph,
          e.vertex = (vFun j).val ∧
          e.reverse.vertex = (vFun ⟨(j.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩).val := by
        intro j
        have hs := hv_step j
        by_cases hj : j.val % 2 = 0
        · simp only [hj, ↓reduceIte] at hs
          rw [← hs]; exact hM₁ (vFun j)
        · simp only [hj, ↓reduceIte] at hs
          rw [← hs]; exact hM₂ (vFun j)
      let C : EvenSimpleCycle P k :=
        { hk := hk_ge2
          verts := ⟨vFun, hv_inj⟩
          darts := fun j => Classical.choose (hdart_ex j)
          dart_src := fun j => (Classical.choose_spec (hdart_ex j)).1
          dart_dst := fun j => (Classical.choose_spec (hdart_ex j)).2 }
      have hMC : ∀ j : Fin (2 * k), ∃ j' : Fin (2 * k), M₁.val (C.verts j) = C.verts j' := by
        intro j
        by_cases hj : j.val % 2 = 0
        · have hs := hv_step j; simp only [hj, ↓reduceIte] at hs
          exact ⟨⟨(j.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩, hs⟩
        · have hj' : (C.prevIdx j).val % 2 = 0 := by
            dsimp only [EvenSimpleCycle.prevIdx_eq]
            have h1 : j.val ≠ 0 := by omega
            have h2 : (j.val + 2 * k - 1) % (2 * k) = j.val - 1 := by
              rw [show j.val + 2 * k - 1 = (j.val - 1) + 2 * k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h2]; omega
          have hs := hv_step (C.prevIdx j); simp only [hj', ↓reduceIte] at hs
          have hnp : (⟨((C.prevIdx j).val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
              j := C.next_prev j
          rw [hnp] at hs
          exact ⟨C.prevIdx j, M₁.apply_eq_of_apply_eq hs⟩
      -- Apply the alternating-cycle parity theorem!
      have hodd := odd_forward_darts_of_alternating_cycle P ori hori C M₁ hM₁ hMC
      -- Flip `M₁` to `M₂` on the cycle `C`, obtaining `M₁'`.
      let Cset : Finset (Fin (2 * m)) := Finset.univ.image C.verts
      have hCset_M1 : ∀ x, x ∈ Cset ↔ M₁.val x ∈ Cset := by
        have himp : ∀ x, x ∈ Cset → M₁.val x ∈ Cset := by
          intro x hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j', hj'⟩ := hMC j
          exact Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hj'.symm⟩
        exact fun x => ⟨himp x, fun h => by simpa using himp (M₁.val x) h⟩
      have hCset_M2 : ∀ x, x ∈ Cset ↔ M₂.val x ∈ Cset := by
        have himp : ∀ x, x ∈ Cset → M₂.val x ∈ Cset := by
          intro x hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          by_cases hj : j.val % 2 = 0
          · have hj' : ¬ (C.prevIdx j).val % 2 = 0 := by
              dsimp only [EvenSimpleCycle.prevIdx_eq]
              by_cases h0 : j.val = 0
              · have hlt0 : 2 * k - 1 < 2 * k := by omega
                rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hlt0]; omega
              · have hlt1 : j.val - 1 < 2 * k := by omega
                rw [show j.val + 2 * k - 1 = (j.val - 1) + 2 * k by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt hlt1]; omega
            have hs := hv_step (C.prevIdx j); simp only [hj', ↓reduceIte] at hs
            have hnp : (⟨((C.prevIdx j).val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ :
                Fin (2 * k)) = j := C.next_prev j
            rw [hnp] at hs
            exact Finset.mem_image.mpr ⟨C.prevIdx j, Finset.mem_univ _,
              (M₂.apply_eq_of_apply_eq hs).symm⟩
          · have hs := hv_step j; simp only [hj, ↓reduceIte] at hs
            exact Finset.mem_image.mpr ⟨⟨(j.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩,
              Finset.mem_univ _, hs.symm⟩
        exact fun x => ⟨himp x, fun h => by simpa using himp (M₂.val x) h⟩
      let M₁' : PerfectMatching (Fin (2 * m)) :=
        PerfectMatching.ofInvolutive
          (f := fun x => if x ∈ Cset then M₂.val x else M₁.val x)
          (fun x => by
            by_cases hx : x ∈ Cset
            · simp only [hx, ↓reduceIte, (hCset_M2 x).mp hx, M₂.apply_apply]
            · simp only [hx, ↓reduceIte, mt (hCset_M1 x).mpr hx, M₁.apply_apply])
          (fun x => by
            by_cases hx : x ∈ Cset
            · simp only [hx, ↓reduceIte]; exact M₂.apply_ne x
            · simp only [hx, ↓reduceIte]; exact M₁.apply_ne x)
      have hM₁'_apply : ∀ u, M₁'.val u = if u ∈ Cset then M₂.val u else M₁.val u := fun u =>
        PerfectMatching.ofInvolutive_apply _ _ u
      have hM₁'_graph : IsGraphMatching P M₁' := by
        intro u; rw [hM₁'_apply]
        by_cases hu : u ∈ Cset
        · simp only [hu, ↓reduceIte]; exact hM₂ u
        · simp only [hu, ↓reduceIte]; exact hM₁ u
      -- `M₁'` agrees with `M₂` on strictly more vertices (at least `v₀` is fixed!).
      have hlt_d : (Finset.univ.filter fun u => M₁'.val u ≠ M₂.val u).card < d := by
        rw [← hd]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu => ?_,
          fun heq => ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hM₁'_apply] at hu ⊢
          by_cases huc : u ∈ Cset
          · simp [huc] at hu
          · simpa [huc] using hu
        · have hv0_in : v₀ ∈ Finset.univ.filter (fun u => M₁.val u ≠ M₂.val u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀_ne⟩
          rw [← heq] at hv0_in
          have hv0_C : v₀ ∈ Cset := Finset.mem_image.mpr
            ⟨C.zeroIdx, Finset.mem_univ _, by simp [C, EvenSimpleCycle.zeroIdx_eq, vFun]⟩
          simp [hM₁'_apply, hv0_C] at hv0_in
      -- Prove `kasteleynSign P ori M₁ = kasteleynSign P ori M₁'` via `π₂ = σC * π₁`!
      have hsign_eq : kasteleynSign P ori M₁ = kasteleynSign P ori M₁' := by
        -- Build `π₁` mapping pairs `0..k-1` to `(C(2r), C(2r+1))` and `k..m-1` to outside pairs.
        let Uout : Finset (Fin (2 * m)) := Finset.univ.filter fun x => x ∉ Cset ∧ x < M₁.val x
        let Vout : Finset (Fin (2 * m)) := Finset.univ.filter fun x => x ∉ Cset ∧ ¬ x < M₁.val x
        have hcard_UV : Uout.card = Vout.card := by
          refine Finset.card_bij (fun x _ => M₁.val x) ?_ ?_ ?_
          · intro x hx
            obtain ⟨hxC, hlt⟩ := (Finset.mem_filter.mp hx).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mt (hCset_M1 x).mpr hxC, ?_⟩
            rw [M₁.apply_apply]; exact not_lt.mpr hlt.le
          · intro x _ y _ h; exact M₁.val.injective h
          · intro y hy
            obtain ⟨hyC, hge⟩ := (Finset.mem_filter.mp hy).2
            have hlt : M₁.val y < y := lt_of_le_of_ne (not_lt.mp hge) (M₁.apply_ne y)
            exact ⟨M₁.val y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mt (hCset_M1 y).mpr hyC,
              by rw [M₁.apply_apply]; exact hlt⟩, M₁.apply_apply y⟩
        have hCset_card : Cset.card = 2 * k := by
          rw [Finset.card_image_of_injective _ C.verts.injective, Finset.card_univ,
            Fintype.card_fin]
        have hcard_out : Uout.card + Vout.card + Cset.card = 2 * m := by
          have h1 := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (2 * m))) \ Cset) (p := fun x => x < M₁.val x)
          have hUeq : (Finset.univ \ Cset).filter (fun x => x < M₁.val x) = Uout := by
            ext x; simp [Uout]
          have hVeq : (Finset.univ \ Cset).filter (fun x => ¬ x < M₁.val x) = Vout := by
            ext x; simp [Vout]
          rw [hUeq, hVeq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
            Fintype.card_fin] at h1
          have hle : Cset.card ≤ 2 * m := by
            simpa using Finset.card_le_univ Cset
          omega
        have hk_le_m : k ≤ m := by omega
        have hcard_Uout : Fintype.card Uout = m - k := by rw [Fintype.card_coe]; omega
        let eOut : Fin (m - k) ≃ Uout := Fintype.equivOfCardEq (by simp [hcard_Uout])
        let π₁Fun (i : Fin (2 * m)) : Fin (2 * m) :=
          if h : i.val < 2 * k then C.verts ⟨i.val, h⟩
          else if i.val % 2 = 0 then (eOut ⟨i.val / 2 - k, by omega⟩).val
          else M₁.val (eOut ⟨i.val / 2 - k, by omega⟩).val
        have hπ₁_inj : Function.Injective π₁Fun := by
          intro i j hij; dsimp only [π₁Fun] at hij
          by_cases hi : i.val < 2 * k <;> by_cases hj : j.val < 2 * k
          · simp only [hi, hj, ↓reduceDIte] at hij
            have := congrArg Fin.val (C.verts.injective hij); ext; exact this
          · simp only [hi, hj, ↓reduceDIte] at hij
            exfalso
            have hinC : π₁Fun i ∈ Cset := by
              simp only [π₁Fun, hi, ↓reduceDIte]
              exact Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩
            have hnotC : (if j.val % 2 = 0 then (eOut ⟨j.val / 2 - k, by omega⟩).val
                else M₁.val (eOut ⟨j.val / 2 - k, by omega⟩).val) ∉ Cset := by
              split_ifs
              · exact (Finset.mem_filter.mp (eOut _).2).2.1
              · exact mt (hCset_M1 _).mpr (Finset.mem_filter.mp (eOut _).2).2.1
            exact hnotC (by simpa [π₁Fun, hi, hij] using hinC)
          · simp only [hi, hj, ↓reduceDIte] at hij
            exfalso
            have hinC : C.verts ⟨j.val, hj⟩ ∈ Cset :=
              Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩
            have hnotC : (if i.val % 2 = 0 then (eOut ⟨i.val / 2 - k, by omega⟩).val
                else M₁.val (eOut ⟨i.val / 2 - k, by omega⟩).val) ∉ Cset := by
              split_ifs
              · exact (Finset.mem_filter.mp (eOut _).2).2.1
              · exact mt (hCset_M1 _).mpr (Finset.mem_filter.mp (eOut _).2).2.1
            exact hnotC (hij ▸ hinC)
          · simp only [hi, hj, ↓reduceDIte] at hij
            by_cases hm1 : i.val % 2 = 0 <;> by_cases hm2 : j.val % 2 = 0
            · simp only [hm1, hm2, ↓reduceIte] at hij
              have hval := congrArg Fin.val (eOut.injective (Subtype.ext hij))
              dsimp only at hval; ext; omega
            · simp only [hm1, hm2, ↓reduceIte] at hij
              have h1 := (Finset.mem_filter.mp (eOut ⟨i.val / 2 - k, by omega⟩).2).2.2
              have h2 := (Finset.mem_filter.mp (eOut ⟨j.val / 2 - k, by omega⟩).2).2.2
              rw [hij, M₁.apply_apply] at h1
              exact absurd (lt_trans h1 h2) (lt_irrefl _)
            · simp only [hm1, hm2, ↓reduceIte] at hij
              have h1 := (Finset.mem_filter.mp (eOut ⟨i.val / 2 - k, by omega⟩).2).2.2
              have h2 := (Finset.mem_filter.mp (eOut ⟨j.val / 2 - k, by omega⟩).2).2.2
              rw [← hij, M₁.apply_apply] at h2
              exact absurd (lt_trans h1 h2) (lt_irrefl _)
            · simp only [hm1, hm2, ↓reduceIte] at hij
              have hval := congrArg Fin.val (eOut.injective (Subtype.ext (M₁.val.injective hij)))
              dsimp only at hval; ext; omega
        let π₁ : Perm (Fin (2 * m)) :=
          Equiv.ofBijective π₁Fun (Finite.injective_iff_bijective.mp hπ₁_inj)
        -- Single `2k`-cycle `σC` shifting `C(j) ↦ C(j + 1)` and fixing `Csetᶜ`.
        let σCFun (x : Fin (2 * m)) : Fin (2 * m) :=
          if h : ∃ j : Fin (2 * k), C.verts j = x then
            C.verts (C.nextIdx (Classical.choose h))
          else x
        let σCInv (x : Fin (2 * m)) : Fin (2 * m) :=
          if h : ∃ j : Fin (2 * k), C.verts j = x then
            C.verts (C.prevIdx (Classical.choose h))
          else x
        have hσC_on : ∀ j : Fin (2 * k), σCFun (C.verts j) = C.verts (C.nextIdx j) := fun j => by
          dsimp only [σCFun]
          have hex : ∃ j', C.verts j' = C.verts j := ⟨j, rfl⟩
          rw [dite_eq_left hex, C.verts.injective (Classical.choose_spec hex)]
        have hσCI_on : ∀ j : Fin (2 * k), σCInv (C.verts j) = C.verts (C.prevIdx j) := fun j => by
          dsimp only [σCInv]
          have hex : ∃ j', C.verts j' = C.verts j := ⟨j, rfl⟩
          rw [dite_eq_left hex, C.verts.injective (Classical.choose_spec hex)]
        let σC : Perm (Fin (2 * m)) :=
          { toFun := σCFun
            invFun := σCInv
            left_inv := fun x => by
              by_cases h : ∃ j, C.verts j = x
              · obtain ⟨j, rfl⟩ := h; rw [hσC_on, hσCI_on, C.prev_next]
              · dsimp only [σCFun, σCInv]; rw [dite_eq_right h, dite_eq_right h]
            right_inv := fun x => by
              by_cases h : ∃ j, C.verts j = x
              · obtain ⟨j, rfl⟩ := h; rw [hσCI_on, hσC_on, C.next_prev]
              · dsimp only [σCFun, σCInv]; rw [dite_eq_right h, dite_eq_right h] }
        have hσC_off : ∀ x ∉ Cset, σC x = x := fun x hx => by
          change σCFun x = x; dsimp only [σCFun]
          exact dite_eq_right fun ⟨j, hj⟩ => hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        -- Sign of the `2k`-cycle `σC` is `-1` (by `sign_eq_neg_one_pow_card_sub_orbitCount`!).
        have hsign_σC : Perm.sign σC = -1 := by
          rw [Perm.sign_eq_neg_one_pow_card_sub_orbitCount]
          have horb : orbitCount σC = 2 * m - 2 * k + 1 := by
            rw [orbitCount_def]
            have hsc_on : ∀ j : Fin (2 * k), σC.SameCycle (C.verts C.zeroIdx) (C.verts j) := by
              intro j
              suffices ∀ n (hn : n < 2 * k), σC.SameCycle (C.verts C.zeroIdx) (C.verts ⟨n, hn⟩) from
                this j.val j.isLt
              intro n; induction n with
              | zero => intro _; exact .rfl
              | succ n ih =>
                intro hn
                have h1 : σC (C.verts ⟨n, by omega⟩) = C.verts ⟨n + 1, hn⟩ := by
                  change σCFun _ = _; rw [hσC_on]
                  congr 1; ext; dsimp only [EvenSimpleCycle.nextIdx_eq]; exact Nat.mod_eq_of_lt hn
                exact (ih (by omega)).trans ⟨1, by simpa using h1⟩
            have hcard_opt : Nat.card (Option {x : Fin (2 * m) // x ∉ Cset}) =
              2 * m - 2 * k + 1 := by
              rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
              have hcomp : (Finset.univ.filter fun x : Fin (2 * m) => x ∉ Cset).card =
                  2 * m - 2 * k := by
                have := Finset.card_filter_add_card_filter_not
                  (s := (Finset.univ : Finset (Fin (2 * m)))) (p := fun x => x ∈ Cset)
                have h1 : Finset.univ.filter (fun x : Fin (2 * m) => x ∈ Cset) = Cset := by
                  ext x; simp
                rw [h1, hCset_card, Finset.card_univ, Fintype.card_fin] at this
                omega
              omega
            rw [← hcard_opt]
            let fOpt (x : Fin (2 * m)) : Option {x : Fin (2 * m) // x ∉ Cset} :=
              if hx : x ∈ Cset then none else some ⟨x, hx⟩
            refine Nat.card_congr (Equiv.ofBijective
              (Quotient.lift fOpt fun x y hxy => by
                dsimp only [fOpt]
                by_cases hx : x ∈ Cset
                · have hy : y ∈ Cset := by
                    obtain ⟨z, rfl⟩ := hxy
                    have hpres : ∀ a ∈ Cset, σC a ∈ Cset := fun a ha => by
                      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
                      change σCFun _ ∈ Cset; rw [hσC_on]
                      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
                    have hpresI : ∀ a ∈ Cset, σC⁻¹ a ∈ Cset := fun a ha => by
                      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
                      change σCInv _ ∈ Cset; rw [hσCI_on]
                      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
                    induction z using Int.induction_on with
                    | zero => simpa using hx
                    | succ n ih => rw [add_comm (n : ℤ) 1, zpow_add, Perm.mul_apply, zpow_one]
                                   exact hpres _ ih
                    | pred n ih =>
                      rw [sub_eq_neg_add, zpow_add, Perm.mul_apply, zpow_neg_one]
                      exact hpresI _ ih
                  simp [hx, hy]
                · have heq : y = x := by
                    obtain ⟨z, rfl⟩ := hxy
                    have hfix : σC x = x := hσC_off x hx
                    have hfixI : σC⁻¹ x = x := (Perm.inv_eq_iff_eq.mpr hfix.symm)
                    induction z using Int.induction_on with
                    | zero => simp
                    | succ n ih => rw [zpow_add_one, Perm.mul_apply, hfix, ih]
                    | pred n ih =>
                      rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, zpow_neg_one, hfixI, ih]
                  subst heq; simp [hx])
              ⟨?_, ?_⟩)
            · intro a b hab
              induction a using Quotient.inductionOn with | _ x =>
                induction b using Quotient.inductionOn with | _ y =>
                  change fOpt x = fOpt y at hab
                  dsimp only [fOpt] at hab
                  by_cases hx : x ∈ Cset <;> by_cases hy : y ∈ Cset
                  · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx
                    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hy
                    exact Quotient.sound ((hsc_on j₁).symm.trans (hsc_on j₂))
                  · rw [dite_eq_left hx, dite_eq_right hy] at hab; cases hab
                  · rw [dite_eq_right hx, dite_eq_left hy] at hab; cases hab
                  · rw [dite_eq_right hx, dite_eq_right hy] at hab
                    have hxy : x = y := congrArg Subtype.val (Option.some.inj hab)
                    rw [hxy]
            · rintro (_ | ⟨x, hx⟩)
              · exact ⟨Quotient.mk _ (C.verts C.zeroIdx), by
                  have h0 : C.verts C.zeroIdx ∈ Cset :=
                    Finset.mem_image.mpr ⟨C.zeroIdx, Finset.mem_univ _, rfl⟩
                  simp [fOpt, h0]⟩
              · exact ⟨Quotient.mk _ x, by simp [fOpt, hx]⟩
          rw [Fintype.card_fin, horb]
          have hsub : 2 * m - (2 * m - 2 * k + 1) = 2 * k - 1 := by omega
          rw [hsub]
          have hodd_pow : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
          exact hodd_pow.neg_one_pow
        let π₂ : Perm (Fin (2 * m)) := σC * π₁
        have hM1_eq : matchingOfPerm π₁ = M₁ := by
          refine PerfectMatching.ext fun x => ?_
          obtain ⟨i, rfl⟩ := π₁.surjective x
          rw [matchingOfPerm_eq, PerfectMatching.congr_val_apply_apply]
          change π₁Fun ((stdMatching m).val i) = M₁.val (π₁Fun i)
          dsimp only [π₁Fun]
          rw [stdMatching_apply]
          by_cases hi : i.val < 2 * k
          · by_cases hm : i.val % 2 = 0
            · have hi1 : i.val + 1 < 2 * k := by omega
              simp only [hm, ↓reduceDIte, hi, hi1]
              have hs := hv_step ⟨i.val, hi⟩
              simp only [hm, ↓reduceIte] at hs
              have hmod : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt hi1
              simpa [C, hmod] using hs.symm
            · have hi1 : i.val - 1 < 2 * k := by omega
              simp only [hm, ↓reduceDIte, hi, hi1]
              have hm1 : (i.val - 1) % 2 = 0 := by omega
              have hs := hv_step ⟨i.val - 1, hi1⟩
              simp only [hm1, ↓reduceIte] at hs
              have hmod : (i.val - 1 + 1) % (2 * k) = i.val := by
                rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
              have hs' : M₁.val (C.verts ⟨i.val - 1, hi1⟩) = C.verts ⟨i.val, hi⟩ := by
                simpa [C, hmod] using hs
              exact (M₁.apply_eq_of_apply_eq hs').symm
          · by_cases hm : i.val % 2 = 0
            · have hi1 : ¬ i.val + 1 < 2 * k := by omega
              have hodd : ¬ (i.val + 1) % 2 = 0 := by omega
              have hfin : (⟨(i.val + 1) / 2 - k, by omega⟩ : Fin (m - k)) =
                  ⟨i.val / 2 - k, by omega⟩ := Fin.ext (by dsimp only; omega)
              simp [hm, hi, hi1, hodd, hfin]
            · have hi1 : ¬ i.val - 1 < 2 * k := by omega
              have hev : (i.val - 1) % 2 = 0 := by omega
              have hfin : (⟨(i.val - 1) / 2 - k, by omega⟩ : Fin (m - k)) =
                  ⟨i.val / 2 - k, by omega⟩ := Fin.ext (by dsimp only; omega)
              simp [hm, hi, hi1, hev, hfin, M₁.apply_apply]
        have hM1'_eq : matchingOfPerm π₂ = M₁' := by
          refine PerfectMatching.ext fun x => ?_
          obtain ⟨i, rfl⟩ := π₂.surjective x
          rw [matchingOfPerm_eq, PerfectMatching.congr_val_apply_apply]
          change σC (π₁Fun ((stdMatching m).val i)) = M₁'.val (σC (π₁Fun i))
          rw [hM₁'_apply]
          by_cases hi : i.val < 2 * k
          · have hpi : π₁Fun i = C.verts ⟨i.val, hi⟩ := by simp [π₁Fun, hi]
            rw [hpi]; change σC (π₁Fun ((stdMatching m).val i)) =
              if σCFun (C.verts ⟨i.val, hi⟩) ∈ Cset then M₂.val (σCFun (C.verts ⟨i.val, hi⟩))
              else M₁.val (σCFun (C.verts ⟨i.val, hi⟩))
            rw [hσC_on]
            have hin : C.verts (C.nextIdx ⟨i.val, hi⟩) ∈ Cset :=
              Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
            simp only [hin, ↓reduceIte]
            by_cases hm : i.val % 2 = 0
            · have hi1 : i.val + 1 < 2 * k := by omega
              have hstd : (stdMatching m).val i = ⟨i.val + 1, by omega⟩ := by
                ext; simp [stdMatching_apply, hm]
              rw [hstd, show π₁Fun ⟨i.val + 1, by omega⟩ = C.verts ⟨i.val + 1, hi1⟩ by
                simp [π₁Fun, hi1]]
              change σCFun (C.verts ⟨i.val + 1, hi1⟩) = _
              rw [hσC_on]
              have hnxt : C.nextIdx ⟨i.val, hi⟩ = ⟨i.val + 1, hi1⟩ := by
                ext; dsimp only [EvenSimpleCycle.nextIdx_eq]; exact Nat.mod_eq_of_lt hi1
              rw [hnxt]
              have hodd : ¬ (i.val + 1) % 2 = 0 := by omega
              have hs := hv_step ⟨i.val + 1, hi1⟩
              simp only [hodd, ↓reduceIte] at hs
              exact hs.symm
            · have hi1 : i.val - 1 < 2 * k := by omega
              have hstd : (stdMatching m).val i = ⟨i.val - 1, by omega⟩ := by
                ext; simp [stdMatching_apply, hm]
              rw [hstd, show π₁Fun ⟨i.val - 1, by omega⟩ = C.verts ⟨i.val - 1, hi1⟩ by
                simp [π₁Fun, hi1]]
              change σCFun (C.verts ⟨i.val - 1, hi1⟩) = _
              rw [hσC_on]
              have hnxt : C.nextIdx ⟨i.val - 1, hi1⟩ = ⟨i.val, hi⟩ := by
                ext; dsimp only [EvenSimpleCycle.nextIdx_eq]
                rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
              rw [hnxt]
              have hs := hv_step ⟨i.val, hi⟩; simp only [hm, ↓reduceIte] at hs
              exact (M₂.apply_eq_of_apply_eq hs).symm
          · have hnot : π₁Fun i ∉ Cset := by
              dsimp only [π₁Fun]; rw [dite_eq_right hi]
              split_ifs
              · exact (Finset.mem_filter.mp (eOut _).2).2.1
              · exact mt (hCset_M1 _).mpr (Finset.mem_filter.mp (eOut _).2).2.1
            have hstd_not : π₁Fun ((stdMatching m).val i) ∉ Cset := by
              have hval : π₁Fun ((stdMatching m).val i) = M₁.val (π₁Fun i) := by
                have := congrArg (fun M => M.val (π₁ i)) hM1_eq
                simpa [π₁, matchingOfPerm_eq, PerfectMatching.congr_val_apply_apply] using this
              rw [hval]; exact mt (hCset_M1 _).mpr hnot
            simp only [hσC_off _ hnot, hσC_off _ hstd_not, hnot, ↓reduceIte]
            have := congrArg (fun M => M.val (π₁ i)) hM1_eq
            simpa [π₁, matchingOfPerm_eq, PerfectMatching.congr_val_apply_apply] using this
        -- Compare `dirTerm K π₁` and `dirTerm K π₂`!
        let K := kasteleynMatrix P ori (fun _ => (1 : ℤ))
        rw [kasteleynSign_eq_pfaffianTerm, kasteleynSign_eq_pfaffianTerm,
          pfaffianTerm_eq_dirTerm (kasteleynMatrix_isSkewSymm P ori _) hM1_eq,
          pfaffianTerm_eq_dirTerm (kasteleynMatrix_isSkewSymm P ori _) hM1'_eq]
        dsimp only [dirTerm_eq]
        have hsign2 : (Perm.sign π₂ : ℤ) = -(Perm.sign π₁ : ℤ) := by
          dsimp only [π₂]; rw [map_mul, hsign_σC]; simp
        rw [hsign2]
        -- Split the product over `r : Fin m` into `r < k` (on `C`) and `r ≥ k` (outside `C`).
        let R_in : Finset (Fin m) := Finset.univ.filter fun r => r.val < k
        have hprod_out :
            (∏ r ∈ R_inᶜ, K (π₂ ⟨2 * r.val, by omega⟩) (π₂ ⟨2 * r.val + 1, by omega⟩)) =
            ∏ r ∈ R_inᶜ, K (π₁ ⟨2 * r.val, by omega⟩) (π₁ ⟨2 * r.val + 1, by omega⟩) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          have hge : ¬ r.val < k := by simpa [R_in] using hr
          have h0 : ¬ 2 * r.val < 2 * k := by omega
          have h1 : ¬ 2 * r.val + 1 < 2 * k := by omega
          have hn0 : π₁ ⟨2 * r.val, by omega⟩ ∉ Cset := by
            change π₁Fun _ ∉ Cset; dsimp only [π₁Fun]; rw [dite_eq_right h0]
            simp [(Finset.mem_filter.mp (eOut _).2).2.1]
          have hn1 : π₁ ⟨2 * r.val + 1, by omega⟩ ∉ Cset := by
            change π₁Fun _ ∉ Cset; dsimp only [π₁Fun]; rw [dite_eq_right h1]
            have hodd : ¬ (2 * r.val + 1) % 2 = 0 := by omega
            rw [ite_eq_right hodd]
            exact mt (hCset_M1 _).mpr (Finset.mem_filter.mp (eOut _).2).2.1
          dsimp only [π₂]; rw [Perm.mul_apply, Perm.mul_apply, hσC_off _ hn0, hσC_off _ hn1]
        -- On `R_in`, the product of `K (π₁ (2r)) (π₁ (2r+1)) * K (π₂ (2r)) (π₂ (2r+1))` equals
        -- `-1`!
        have hprod_in_mul :
            (∏ r ∈ R_in, K (π₁ ⟨2 * r.val, by omega⟩) (π₁ ⟨2 * r.val + 1, by omega⟩)) *
            (∏ r ∈ R_in, K (π₂ ⟨2 * r.val, by omega⟩) (π₂ ⟨2 * r.val + 1, by omega⟩)) = -1 := by
          have h1 : (∏ r ∈ R_in, K (π₁ ⟨2 * r.val, by omega⟩) (π₁ ⟨2 * r.val + 1, by omega⟩)) =
              ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * k) => j.val % 2 = 0),
                (if dartFwd ori (C.darts j) then (1 : ℤ) else -1) := by
            refine Finset.prod_bij (fun r hr => ⟨2 * r.val, by
              have := (Finset.mem_filter.mp hr).2; omega⟩) ?_ ?_ ?_ ?_
            · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
            · intro r₁ _ r₂ _ h; ext; have hval := congrArg Fin.val h; dsimp only at hval; omega
            · intro j hj
              have hev := (Finset.mem_filter.mp hj).2
              refine ⟨⟨j.val / 2, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                Fin.ext (by dsimp only; omega)⟩
            · intro r hr
              have hlt : r.val < k := (Finset.mem_filter.mp hr).2
              have h0 : π₁ ⟨2 * r.val, by omega⟩ = C.verts ⟨2 * r.val, by omega⟩ := by
                change π₁Fun _ = _; simp [π₁Fun, show 2 * r.val < 2 * k by omega]
              have h1 : π₁ ⟨2 * r.val + 1, by omega⟩ = C.verts ⟨2 * r.val + 1, by omega⟩ := by
                change π₁Fun _ = _; simp [π₁Fun, show 2 * r.val + 1 < 2 * k by omega]
              rw [h0, h1]
              have hd := kasteleynMatrix_apply_of_dart P ori (fun _ => (1 : ℤ))
                (v := C.verts ⟨2 * r.val + 1, by omega⟩)
                (C.dart_src ⟨2 * r.val, by omega⟩)
                (by
                  rw [C.dart_dst]; congr 1; congr 1; ext; dsimp only
                  exact Nat.mod_eq_of_lt (by omega))
              simpa [K] using hd
          have h2 : (∏ r ∈ R_in, K (π₂ ⟨2 * r.val, by omega⟩) (π₂ ⟨2 * r.val + 1, by omega⟩)) =
              ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * k) => j.val % 2 ≠ 0),
                (if dartFwd ori (C.darts j) then (1 : ℤ) else -1) := by
            refine Finset.prod_bij (fun r hr => ⟨2 * r.val + 1, by
              have := (Finset.mem_filter.mp hr).2; omega⟩) ?_ ?_ ?_ ?_
            · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
            · intro r₁ _ r₂ _ h; ext; have hval := congrArg Fin.val h; dsimp only at hval; omega
            · intro j hj
              have hodd := (Finset.mem_filter.mp hj).2
              refine ⟨⟨j.val / 2, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
                Fin.ext (by dsimp only; omega)⟩
            · intro r hr
              have hlt : r.val < k := (Finset.mem_filter.mp hr).2
              have h0 : π₂ ⟨2 * r.val, by omega⟩ = C.verts ⟨2 * r.val + 1, by omega⟩ := by
                dsimp only [π₂]; rw [Perm.mul_apply]
                change σCFun (π₁Fun _) = _
                rw [show π₁Fun ⟨2 * r.val, by omega⟩ = C.verts ⟨2 * r.val, by omega⟩ by
                  simp [π₁Fun, show 2 * r.val < 2 * k by omega], hσC_on]
                congr 1; ext; dsimp only [EvenSimpleCycle.nextIdx_eq]
                exact Nat.mod_eq_of_lt (by omega)
              have h1 : π₂ ⟨2 * r.val + 1, by omega⟩ =
                  C.verts ⟨(2 * r.val + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
                dsimp only [π₂]; rw [Perm.mul_apply]
                change σCFun (π₁Fun _) = _
                rw [show π₁Fun ⟨2 * r.val + 1, by omega⟩ = C.verts ⟨2 * r.val + 1, by omega⟩ by
                  simp [π₁Fun, show 2 * r.val + 1 < 2 * k by omega], hσC_on]
                rfl
              rw [h0, h1]
              have hd := kasteleynMatrix_apply_of_dart P ori (fun _ => (1 : ℤ))
                (C.dart_src ⟨2 * r.val + 1, by omega⟩) (C.dart_dst ⟨2 * r.val + 1, by omega⟩)
              simpa [K] using hd
          rw [h1, h2, Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun j : Fin (2 * k) => j.val % 2 = 0)]
          -- Product of `(if b j then 1 else -1)` over `2k` entries equals `(-1)^(# of true)` =
          -- `-1`!
          have hsign_prod : ∀ (S : Finset (Fin (2 * k))),
              (∏ j ∈ S, (if dartFwd ori (C.darts j) then (1 : ℤ) else -1)) =
              (-1 : ℤ) ^ (S.card - (S.filter fun j => dartFwd ori (C.darts j) = true).card) := by
            intro S
            rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => dartFwd ori (C.darts j) =
              true)]
            have hp1 : (∏ j ∈ S.filter (fun j => dartFwd ori (C.darts j) = true),
                if dartFwd ori (C.darts j) then (1 : ℤ) else -1) = 1 :=
              Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2]
            have hp2 : (∏ j ∈ S.filter (fun j => ¬ dartFwd ori (C.darts j) = true),
                if dartFwd ori (C.darts j) then (1 : ℤ) else -1) =
                (-1 : ℤ) ^ (S.filter fun j => ¬ dartFwd ori (C.darts j) = true).card := by
              have hp2_eq : ∀ j ∈ S.filter (fun j => ¬ dartFwd ori (C.darts j) = true),
                  (if dartFwd ori (C.darts j) then (1 : ℤ) else -1) = -1 := fun j hj => by
                simp [(Finset.mem_filter.mp hj).2]
              rw [Finset.prod_congr rfl hp2_eq, Finset.prod_const]
            have hcard := Finset.card_filter_add_card_filter_not
              (s := S) (p := fun j => dartFwd ori (C.darts j) = true)
            rw [hp1, one_mul, hp2, show (S.filter fun j => ¬ dartFwd ori (C.darts j) = true).card =
              S.card - (S.filter fun j => dartFwd ori (C.darts j) = true).card by omega]
          rw [hsign_prod, Finset.card_univ, Fintype.card_fin]
          have hodd_c : (Finset.univ.filter fun j : Fin (2 * k) => dartFwd ori (C.darts j) =
            true).card % 2 = 1 :=
            of_decide_eq_true hodd
          have hle_c : (Finset.univ.filter fun j : Fin (2 * k) => dartFwd ori (C.darts j) =
            true).card ≤ 2 * k := by
            simpa using Finset.card_le_univ
              (Finset.univ.filter fun j : Fin (2 * k) => dartFwd ori (C.darts j) = true)
          have hodd_sub : Odd (2 * k - (Finset.univ.filter fun j : Fin (2 * k) =>
              dartFwd ori (C.darts j) = true).card) :=
            Nat.odd_iff.mpr (by omega)
          exact hodd_sub.neg_one_pow
        have hsq_in : (∏ r ∈ R_in, K (π₁ ⟨2 * r.val, by omega⟩) (π₁ ⟨2 * r.val + 1, by omega⟩)) *
            (∏ r ∈ R_in, K (π₁ ⟨2 * r.val, by omega⟩) (π₁ ⟨2 * r.val + 1, by omega⟩)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun r hr => ?_
          have hlt : r.val < k := (Finset.mem_filter.mp hr).2
          have h0 : π₁ ⟨2 * r.val, by omega⟩ = C.verts ⟨2 * r.val, by omega⟩ := by
            change π₁Fun _ = _; simp [π₁Fun, show 2 * r.val < 2 * k by omega]
          have h1 : π₁ ⟨2 * r.val + 1, by omega⟩ = C.verts ⟨2 * r.val + 1, by omega⟩ := by
            change π₁Fun _ = _; simp [π₁Fun, show 2 * r.val + 1 < 2 * k by omega]
          rw [h0, h1]
          have hd := kasteleynMatrix_apply_of_dart P ori (fun _ => (1 : ℤ))
            (v := C.verts ⟨2 * r.val + 1, by omega⟩)
            (C.dart_src ⟨2 * r.val, by omega⟩)
            (by
              rw [C.dart_dst]; congr 1; congr 1; ext; dsimp only
              exact Nat.mod_eq_of_lt (by omega))
          dsimp only [K]; rw [hd]; cases dartFwd ori (C.darts ⟨2 * r.val, by omega⟩) <;> simp
        have hprod_in_neg :
            (∏ r ∈ R_in, K (π₂ ⟨2 * r.val, by omega⟩) (π₂ ⟨2 * r.val + 1, by omega⟩)) =
            -(∏ r ∈ R_in, K (π₁ ⟨2 * r.val, by omega⟩) (π₁ ⟨2 * r.val + 1, by omega⟩)) := by
          set A := ∏ r ∈ R_in, K (π₁ ⟨2 * r.val, by omega⟩) (π₁ ⟨2 * r.val + 1, by omega⟩)
          set B := ∏ r ∈ R_in, K (π₂ ⟨2 * r.val, by omega⟩) (π₂ ⟨2 * r.val + 1, by omega⟩)
          calc B = (A * A) * B := by rw [hsq_in, one_mul]
            _ = A * (A * B) := by ring
            _ = A * (-1) := by rw [hprod_in_mul]
            _ = -A := by ring
        rw [← Finset.prod_mul_prod_compl R_in, ← Finset.prod_mul_prod_compl R_in,
          hprod_out, hprod_in_neg]
        simp only [smul_eq_mul]; ring
      exact hsign_eq.trans (ih _ hlt_d M₁' rfl hM₁'_graph)

/-- **Kasteleyn's Pfaffian Matching Theorem**: for any Kasteleyn orientation `ori` on a simple
planar graph `P` of numerical genus zero, there is a uniform sign `ε ∈ {+1, -1}` such that for
every commutative ring `R` and every edge weighting `w : Fin P.graph.edges.length → R`,
`pfaffian (kasteleynMatrix P ori w) = ε • ∑ M ∈ GraphMatchings(P), ∏ e ∈ M, w e`. -/
theorem pfaffian_kasteleynMatrix {m : ℕ} (P : SimplePlanarGraph m)
    (ori : Fin P.graph.edges.length → Bool) (hori : IsKasteleynOrientation P.rot ori) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ (R : Type*) [CommRing R] (w : Fin P.graph.edges.length → R),
        pfaffian (kasteleynMatrix P ori w) =
          ε • ∑ M ∈ @Finset.filter _ (IsGraphMatching P) (fun _ => Classical.propDecidable _)
              Finset.univ,
            ∏ i ∈ matchingEdgeSet P M, w i := by
  classical
  by_cases hex : ∃ M : PerfectMatching (Fin (2 * m)), IsGraphMatching P M
  · obtain ⟨M₀, hM₀⟩ := hex
    refine ⟨kasteleynSign P ori M₀, (pfaffianTerm_kasteleynMatrix_of_mem P ori
      (fun _ => (1 : ℤ)) hM₀).2, fun R _ w => ?_⟩
    rw [pfaffian_eq_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsGraphMatching P)]
    have hzero : ∑ M ∈ Finset.univ.filter (fun M => ¬ IsGraphMatching P M),
        pfaffianTerm (kasteleynMatrix P ori w) M = 0 :=
      Finset.sum_eq_zero fun M hM =>
        pfaffianTerm_kasteleynMatrix_of_not_mem P ori w (Finset.mem_filter.mp hM).2
    rw [hzero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hMg : IsGraphMatching P M := (Finset.mem_filter.mp hM).2
    rw [(pfaffianTerm_kasteleynMatrix_of_mem P ori w hMg).1,
      kasteleynSign_eq_of_isGraphMatching P ori hori hMg hM₀]
  · refine ⟨1, Or.inl rfl, fun R _ w => ?_⟩
    have hemp : Finset.univ.filter (IsGraphMatching P) = ∅ := by
      ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun h => hex ⟨M, h⟩
    rw [hemp, Finset.sum_empty, smul_zero, pfaffian_eq_sum]
    exact Finset.sum_eq_zero fun M _ =>
      pfaffianTerm_kasteleynMatrix_of_not_mem P ori w (fun h => hex ⟨M, h⟩)

end SignCoherence


end Papers.arxiv_2512_09374
