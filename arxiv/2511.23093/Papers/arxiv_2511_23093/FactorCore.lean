module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Čertík, Andreas Emil Feldmann,
   Jaroslav Nešetřil, Paweł Rzążewski, "On Computational Aspects of Ordered Matching Problems",
   arXiv:2511.23093, https://arxiv.org/abs/2511.23093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23093.Defs
public import Papers.arxiv_2511_23093.IntervalEqv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort

/-!
# Reachability, `H₀`-Factor Recognition, and Collapsible Copy-Block Cores

Constructs the connected-component reachability equivalence `reachEqv`, exact `H₀`-factor
recognition `isFactorBool`, and the collapsible copy-block core quotient `factorCoreEqv` /
`factorCoreOpt` used in Section 5 Theorem 4 (`thm:H0FPT`, `main.tex:430-432`) of Čertík,
Feldmann, Nešetřil, and Rzążewski, *On Computational Aspects of Ordered Matching Problems*
(`arXiv:2511.23093`).

## Main definitions

* `reachStep`, `reachEqv`: exact connected-component reachability matrix on `Fin G.numVertices`.
* `isFactorBool`: decides whether an ordered graph is an ordered `H₀`-factor.
* `isFactorCollapsibleBlockBool`, `factorCoreEqv`, `factorCoreOpt`: collapsible copy-block core
  algorithm for ordered `H₀`-factors.

## Main results

* `isFactorBool_eq_true_iff`:
  `isFactorBool H₀ G = true ↔ IsOrderedFactor H₀.toSimpleGraph G.toSimpleGraph`.
* `factor_hom_rigid`: every ordered homomorphism from a connected ordered core `H₀` into an ordered
  `H₀`-factor maps onto a connected component isomorphically.
* `factorCore_spec`: existence, retract, and minimality of the `H₀`-factor core.
-/

public section

namespace Papers.arxiv_2511_23093

/-! ### Polynomial-time connected-component reachability and `H₀`-factor recognition -/

/-- One transitive-reachability closure round on `G`. -/
@[expose]
def reachStep (G : OrderedGraph) (eqv : List Bool) : List Bool :=
  let n := G.numVertices
  mkRel n fun u v =>
    decide (u = v) || eqvGet n eqv u v || G.adjBool u v ||
      (List.range n).any fun w => eqvGet n eqv u w && eqvGet n eqv w v

/-- Exact reachability matrix on `Fin G.numVertices` as a flat `n * n` bitstring. -/
@[expose]
def reachEqv (G : OrderedGraph) : List Bool :=
  (reachStep G)^[G.numVertices * G.numVertices] (initEqv G.numVertices)

/-- Characterization of `reachStep` in terms of `mkRel`. -/
theorem reachStep_eq_mkRel (G : OrderedGraph) (eqv : List Bool) :
    reachStep G eqv =
      mkRel G.numVertices fun u v =>
        decide (u = v) || eqvGet G.numVertices eqv u v || G.adjBool u v ||
          (List.range G.numVertices).any fun w =>
            eqvGet G.numVertices eqv u w && eqvGet G.numVertices eqv w v := rfl

/-- Characterization of `reachEqv` as iterated `reachStep`. -/
theorem reachEqv_eq_iterate (G : OrderedGraph) :
    reachEqv G = (reachStep G)^[G.numVertices * G.numVertices] (initEqv G.numVertices) := rfl

private theorem length_reachStep (G : OrderedGraph) (eqv : List Bool) :
    (reachStep G eqv).length = G.numVertices * G.numVertices :=
  length_mkRel G.numVertices _

/-- Length invariant of iterated `reachStep`. -/
theorem length_iterate_reachStep (G : OrderedGraph) (k : ℕ) :
    ((reachStep G)^[k] (initEqv G.numVertices)).length = G.numVertices * G.numVertices := by
  cases k with
  | zero => exact length_mkRel G.numVertices _
  | succ k => rw [Function.iterate_succ_apply']; exact length_reachStep G _

private theorem reachStep_mono (G : OrderedGraph) (eqv : List Bool)
    {u v : ℕ} (hu : u < G.numVertices) (hv : v < G.numVertices)
    (h : eqvGet G.numVertices eqv u v = true) :
    eqvGet G.numVertices (reachStep G eqv) u v = true := by
  simp [reachStep, eqvGet_mkRel hu hv, h]

private theorem reachStep_fixpoint (G : OrderedGraph) :
    reachStep G (reachEqv G) = reachEqv G := by
  set n := G.numVertices
  set step := reachStep G
  set init := initEqv n
  by_cases hn : n = 0
  · have hG0 : G.numVertices = 0 := hn
    simp [reachEqv, step, reachStep, initEqv_zero, mkRel_zero, hG0]
  have hinit_cnt : n ≤ init.countP id := by
    have hsub : ∀ l : List Bool, (l.filter id).length =
        ((List.range l.length).filter fun i => l.getD i false).length := fun l => by
      have hmap : l = (List.range l.length).map fun i => l.getD i false := by
        apply List.ext_getElem (by simp); intro i hi _
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
      conv_lhs => rw [hmap]
      rw [List.filter_map, List.length_map]
      rfl
    have hlen_init : init.length = n * n := length_mkRel n _
    rw [List.countP_eq_length_filter, hsub init, hlen_init]
    have hdiag : ((List.range n).map fun u => u * n + u).toFinset ⊆
        ((List.range (n * n)).filter fun i => init.getD i false).toFinset := by
      intro x hx; simp only [List.mem_toFinset, List.mem_map, List.mem_range,
        List.mem_filter] at hx ⊢
      obtain ⟨u, hu, rfl⟩ := hx
      have hlt : u * n + u < n * n := by
        calc u * n + u < u * n + n := Nat.add_lt_add_left hu _
          _ = (u + 1) * n := (Nat.succ_mul u n).symm
          _ ≤ n * n := Nat.mul_le_mul_right n hu
      refine ⟨hlt, ?_⟩; change eqvGet n init u u = true
      simp [init, eqvGet_initEqv hu hu]
    have hcard := Finset.card_le_card hdiag
    have hnd : ((List.range n).map fun u => u * n + u).Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have : (a * n + a) / n = (b * n + b) / n := congrArg (· / n) heq
      rw [Nat.mul_comm a n, Nat.mul_comm b n] at this
      simpa [Nat.mul_add_div hpos, Nat.div_eq_of_lt (List.mem_range.mp ha),
        Nat.div_eq_of_lt (List.mem_range.mp hb)] using this
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range,
      List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hcard
    exact hcard
  have hfix : ∃ k ≤ n * n, step (step^[k] init) = step^[k] init := by
    by_contra hno; push Not at hno
    have hgrow : ∀ k ≤ n * n, n + k ≤ (step^[k] init).countP id := by
      intro k; induction k with
      | zero => intro _; simpa using hinit_cnt
      | succ k ih =>
        intro hk
        have hlt_step : (step^[k] init).countP id < (step^[k + 1] init).countP id := by
          rw [Function.iterate_succ_apply']
          apply countP_lt_of_mono_ne
          · rw [length_iterate_reachStep, length_reachStep]
          · intro idx h1 h2 htrue
            have hlen1 : (step^[k] init).length = n * n := length_iterate_reachStep G k
            have hu : idx / n < n := Nat.div_lt_of_lt_mul (by rw [← hlen1]; exact h1)
            have hv : idx % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
            have hidx : (idx / n) * n + idx % n = idx := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
            have hget : eqvGet n (step^[k] init) (idx / n) (idx % n) = true := by
              change (step^[k] init).getD ((idx / n) * n + idx % n) false = true
              rw [hidx, List.getD_eq_getElem _ _ h1]; exact htrue
            have hget' : eqvGet n (step (step^[k] init)) (idx / n) (idx % n) = true :=
              reachStep_mono G _ hu hv hget
            change (step (step^[k] init)).getD ((idx / n) * n + idx % n) false = true at hget'
            rwa [hidx, List.getD_eq_getElem _ _ h2] at hget'
          · exact (hno k (by omega)).symm
        have := ih (by omega); omega
    have hbig := hgrow (n * n) le_rfl
    have hmax : (step^[n * n] init).countP id ≤ n * n := by
      have := List.countP_le_length (p := id) (l := step^[n * n] init)
      rwa [length_iterate_reachStep] at this
    omega
  obtain ⟨k, hk, hfix_k⟩ := hfix
  have hstay : ∀ m, step^[m] (step^[k] init) = step^[k] init := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hfix_k]
  have heq : reachEqv G = step^[k] init := by
    change step^[n * n] init = step^[k] init
    have hsub : n * n = (n * n - k) + k := by omega
    rw [hsub, Function.iterate_add_apply, hstay]
  rw [heq, hfix_k]

/-- `reachEqv G` characterizes graph reachability on `Fin G.numVertices`. -/
theorem eqvGet_reachEqv_iff (G : OrderedGraph) (u v : Fin G.numVertices) :
    eqvGet G.numVertices (reachEqv G) u.val v.val = true ↔ G.toSimpleGraph.Reachable u v := by
  have hfix := reachStep_fixpoint G
  constructor
  · -- Show by induction on `k` that `step^[k] init` only relates reachable vertices.
    have hsound : ∀ k : ℕ, ∀ a b : Fin G.numVertices,
        eqvGet G.numVertices ((reachStep G)^[k] (initEqv G.numVertices)) a.val b.val = true →
        G.toSimpleGraph.Reachable a b := by
      intro k; induction k with
      | zero =>
        intro a b h
        simp only [Function.iterate_zero, id_eq, eqvGet_initEqv a.isLt b.isLt,
          decide_eq_true_eq] at h
        rw [Fin.ext h]
      | succ k ih =>
        intro a b h
        rw [Function.iterate_succ_apply', reachStep, eqvGet_mkRel a.isLt b.isLt] at h
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
          Bool.and_eq_true] at h
        rcases h with (((hab | h1) | hadj) | ⟨w, hw, h1, h2⟩)
        · rw [Fin.ext hab]
        · exact ih a b h1
        · exact SimpleGraph.Adj.reachable ((G.adjBool_eq_true_iff a b).mp hadj)
        · exact (ih a ⟨w, hw⟩ h1).trans (ih ⟨w, hw⟩ b h2)
    exact hsound _ u v
  · intro hreach
    obtain ⟨w⟩ := hreach
    induction w with
    | nil =>
      rename_i a
      rw [← hfix, reachStep, eqvGet_mkRel a.isLt a.isLt]; simp
    | cons hab p ih =>
      rename_i a b c
      have hab_eq : eqvGet G.numVertices (reachEqv G) a.val b.val = true := by
        rw [← hfix, reachStep, eqvGet_mkRel a.isLt b.isLt]
        simp [(G.adjBool_eq_true_iff a b).mpr hab]
      rw [← hfix, reachStep, eqvGet_mkRel a.isLt c.isLt]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      exact Or.inr ⟨b.val, b.isLt, hab_eq, ih⟩

/-- Executable polynomial-time recognition of ordered `H₀`-factors (for fixed connected `H₀`). -/
@[expose]
def isFactorBool (H₀ G : OrderedGraph) : Bool :=
  let reach := reachEqv G
  (List.range G.numVertices).all fun u =>
    let comp := (List.range G.numVertices).filter fun v => eqvGet G.numVertices reach u v
    decide (comp.length = H₀.numVertices) &&
      (List.range H₀.numVertices).all fun a =>
        (List.range H₀.numVertices).all fun b =>
          H₀.adjBool a b == G.adjBool (comp.getD a 0) (comp.getD b 0)

/-- Characterization of `isFactorBool` as componentwise isomorphism check. -/
theorem isFactorBool_eq_all (H₀ G : OrderedGraph) :
    isFactorBool H₀ G =
      (List.range G.numVertices).all fun u =>
        let comp :=
          (List.range G.numVertices).filter fun v => eqvGet G.numVertices (reachEqv G) u v
        decide (comp.length = H₀.numVertices) &&
          (List.range H₀.numVertices).all fun a =>
            (List.range H₀.numVertices).all fun b =>
              H₀.adjBool a b == G.adjBool (comp.getD a 0) (comp.getD b 0) := rfl

/-- `isFactorBool H₀ G = true` iff `G` is an ordered `H₀`-factor (when `H₀` is connected). -/
theorem isFactorBool_eq_true_iff {H₀ : OrderedGraph} (hConn : H₀.toSimpleGraph.Connected)
    (G : OrderedGraph) :
    isFactorBool H₀ G = true ↔ IsOrderedFactor H₀.toSimpleGraph G.toSimpleGraph := by
  classical
  have hreach_eqv : ∀ u v : Fin G.numVertices,
      eqvGet G.numVertices (reachEqv G) u.val v.val = true ↔ G.toSimpleGraph.Reachable u v :=
    eqvGet_reachEqv_iff G
  constructor
  · intro h
    simp only [isFactorBool, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    -- Component representatives (minimum vertex of each connected component).
    let compOf : Fin G.numVertices → List ℕ := fun u =>
      (List.range G.numVertices).filter fun v => eqvGet G.numVertices (reachEqv G) u.val v
    have hcomp_sorted : ∀ u, (compOf u).Pairwise (· < ·) := fun u =>
      List.pairwise_lt_range.filter _
    have hcomp_len : ∀ u, (compOf u).length = H₀.numVertices := fun u => (h u.val u.isLt).1
    have hcomp_mem : ∀ u v : Fin G.numVertices, v.val ∈ compOf u ↔ G.toSimpleGraph.Reachable u v :=
      fun u v => by
        simp [compOf, List.mem_filter, List.mem_range, v.isLt, hreach_eqv]
    have hcomp_eq : ∀ u v : Fin G.numVertices, G.toSimpleGraph.Reachable u v →
      compOf u = compOf v := by
      intro u v huv
      apply list_eq_of_perm_of_pairwise_lt _ (hcomp_sorted u) (hcomp_sorted v)
      rw [List.perm_ext_iff_of_nodup (hcomp_sorted u).nodup (hcomp_sorted v).nodup]
      intro x; simp only [compOf, List.mem_filter, List.mem_range]
      exact and_congr_right fun hx => by
        rw [hreach_eqv u ⟨x, hx⟩, hreach_eqv v ⟨x, hx⟩]
        exact ⟨fun hux => huv.symm.trans hux, fun hvx => huv.trans hvx⟩
    -- Build canonical component index `reps` using `Finset` of components (or `eqvReps` on reach).
    let compMin : Fin G.numVertices → Fin G.numVertices := fun u =>
      ⟨(compOf u)[0]'(by rw [hcomp_len]; obtain ⟨a₀⟩ := hConn.nonempty; have := a₀.isLt; omega),
       List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1⟩
    have hcompMin_reach : ∀ u, G.toSimpleGraph.Reachable u (compMin u) := fun u =>
      (hcomp_mem u (compMin u)).mp (List.getElem_mem _)
    let reps : List ℕ := (List.range G.numVertices).filter fun u =>
      (List.range G.numVertices).all fun w => !eqvGet G.numVertices (reachEqv G) u w || decide (u ≤
        w)
    have hreps_spec : ∀ u : Fin G.numVertices,
        ∃! c : Fin reps.length, G.toSimpleGraph.Reachable u ⟨reps[c.val],
          List.mem_range.mp (List.mem_filter.mp (List.getElem_mem c.isLt)).1⟩ := by
      intro u
      have hmin_mem : (compMin u).val ∈ reps := by
        simp only [reps, List.mem_filter, List.mem_range, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_true_eq]
        refine ⟨(compMin u).isLt, fun w hw => ?_⟩
        by_cases hr : eqvGet G.numVertices (reachEqv G) (compMin u).val w = true
        · right
          have hmem : w ∈ compOf u := (hcomp_mem u ⟨w, hw⟩).mpr
            ((hcompMin_reach u).trans ((hreach_eqv (compMin u) ⟨w, hw⟩).mp hr))
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
          rcases Nat.eq_zero_or_pos idx with rfl | hpos
          · exact le_rfl
          · exact le_of_lt (List.pairwise_iff_getElem.mp (hcomp_sorted u) 0 idx _ hidx hpos)
        · left; exact Bool.eq_false_iff.mpr hr
      obtain ⟨c, hc, hc_eq⟩ := List.mem_iff_getElem.mp hmin_mem
      refine ⟨⟨c, hc⟩, by simpa [hc_eq] using hcompMin_reach u, fun c' hc' => ?_⟩
      have hrep_c := List.mem_filter.mp (List.getElem_mem hc)
      have hrep_c' := List.mem_filter.mp (List.getElem_mem c'.isLt)
      have hr1 : G.toSimpleGraph.Reachable ⟨reps[c], List.mem_range.mp hrep_c.1⟩
          ⟨reps[c'.val], List.mem_range.mp hrep_c'.1⟩ :=
        ((by simpa [hc_eq] using hcompMin_reach u : G.toSimpleGraph.Reachable u _).symm).trans hc'
      have hle1 : reps[c] ≤ reps[c'.val] := by
        have := List.all_eq_true.mp hrep_c.2 reps[c'.val] hrep_c'.1
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
        exact this.resolve_left (by simp [(hreach_eqv _ _).mpr hr1])
      have hle2 : reps[c'.val] ≤ reps[c] := by
        have := List.all_eq_true.mp hrep_c'.2 reps[c] hrep_c.1
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
        exact this.resolve_left (by simp [(hreach_eqv _ _).mpr hr1.symm])
      exact Fin.ext ((List.nodup_range.filter _).getElem_inj_iff.mp (le_antisymm hle2 hle1))
    let cOf : Fin G.numVertices → Fin reps.length := fun u => (hreps_spec u).choose
    have hcOf_reach : ∀ u, G.toSimpleGraph.Reachable u
        ⟨reps[(cOf u).val],
          List.mem_range.mp (List.mem_filter.mp (List.getElem_mem (cOf u).isLt)).1⟩ :=
      fun u => (hreps_spec u).choose_spec.1
    have hcOf_eq_iff : ∀ u v, cOf u = cOf v ↔ G.toSimpleGraph.Reachable u v := by
      intro u v; constructor
      · intro h
        have hv := hcOf_reach v
        have heq : (⟨reps[(cOf v).val],
            List.mem_range.mp (List.mem_filter.mp (List.getElem_mem (cOf v).isLt)).1⟩ :
            Fin G.numVertices) =
          ⟨reps[(cOf u).val],
            List.mem_range.mp (List.mem_filter.mp (List.getElem_mem (cOf u).isLt)).1⟩ := by
          simp [h]
        rw [heq] at hv
        exact (hcOf_reach u).trans hv.symm
      · intro h; exact ((hreps_spec u).choose_spec.2 (cOf v) (h.trans (hcOf_reach v))).symm
    let posOf : Fin G.numVertices → Fin H₀.numVertices := fun u =>
      let idx := (compOf u).idxOf u.val
      ⟨idx, by
        rw [← hcomp_len u]
        exact List.idxOf_lt_length_iff.mpr ((hcomp_mem u u).mpr (SimpleGraph.Reachable.refl u))⟩
    let fwd : Fin G.numVertices → Fin reps.length × Fin H₀.numVertices := fun u => (cOf u, posOf u)
    let bwd : Fin reps.length × Fin H₀.numVertices → Fin G.numVertices := fun p =>
      let r : Fin G.numVertices :=
        ⟨reps[p.1.val], List.mem_range.mp (List.mem_filter.mp (List.getElem_mem p.1.isLt)).1⟩
      ⟨(compOf r)[p.2.val]'(by rw [hcomp_len r]; exact p.2.isLt),
       List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1⟩
    have hleft_inv : Function.LeftInverse bwd fwd := by
      intro u
      have hr : G.toSimpleGraph.Reachable u
          ⟨reps[(cOf u).val], List.mem_range.mp (List.mem_filter.mp
            (List.getElem_mem (cOf u).isLt)).1⟩ := hcOf_reach u
      have hce : compOf ⟨reps[(cOf u).val], _⟩ = compOf u := (hcomp_eq _ _ hr).symm
      apply Fin.ext
      simp only [bwd, fwd, posOf]
      simp_rw [hce]
      exact List.getElem_idxOf _
    have hright_inv : Function.RightInverse bwd fwd := by
      rintro ⟨c, a⟩
      let r : Fin G.numVertices :=
        ⟨reps[c.val], List.mem_range.mp (List.mem_filter.mp (List.getElem_mem c.isLt)).1⟩
      have hrb : G.toSimpleGraph.Reachable r (bwd (c, a)) := (hcomp_mem r _).mp (List.getElem_mem _)
      have hc_eq : cOf (bwd (c, a)) = c := by
        exact ((hreps_spec (bwd (c, a))).choose_spec.2 c hrb.symm).symm
      have hce : compOf (bwd (c, a)) = compOf r := (hcomp_eq _ _ hrb).symm
      refine Prod.ext hc_eq ?_
      apply Fin.ext
      simp only [fwd, posOf]
      simp_rw [hce]
      dsimp only [bwd, r]
      exact ((hcomp_sorted r).nodup).idxOf_getElem a.val (by rw [hcomp_len]; exact a.isLt)
    let e : Fin G.numVertices ≃ Fin reps.length × Fin H₀.numVertices :=
      ⟨fwd, bwd, hleft_inv, hright_inv⟩
    refine ⟨reps.length, e, ?_, ?_⟩
    · intro u v
      constructor
      · intro huv
        have hreach : G.toSimpleGraph.Reachable u v := huv.reachable
        refine ⟨(hcOf_eq_iff u v).mpr hreach, ?_⟩
        have hcomp_uv := hcomp_eq u v hreach
        have hadj_check := (h u.val u.isLt).2 (posOf u).val (posOf u).isLt
          (posOf v).val (posOf v).isLt
        have hu_get : (compOf u).getD (posOf u).val 0 = u.val := by
          rw [List.getD_eq_getElem _ _ (by rw [hcomp_len]; exact (posOf u).isLt)]
          exact List.getElem_idxOf _
        have hv_get : (compOf u).getD (posOf v).val 0 = v.val := by
          rw [List.getD_eq_getElem _ _ (by rw [hcomp_len]; exact (posOf v).isLt)]
          change (compOf u)[(compOf v).idxOf v.val]'_ = v.val
          simp_rw [hcomp_uv]; exact List.getElem_idxOf _
        change (H₀.adjBool (posOf u).val (posOf v).val =
          G.adjBool ((compOf u).getD (posOf u).val 0)
            ((compOf u).getD (posOf v).val 0)) at hadj_check
        rw [hu_get, hv_get, (G.adjBool_eq_true_iff u v).mpr huv] at hadj_check
        exact (H₀.adjBool_eq_true_iff (posOf u) (posOf v)).mp hadj_check
      · rintro ⟨hce, hadj0⟩
        have hreach : G.toSimpleGraph.Reachable u v := (hcOf_eq_iff u v).mp hce
        have hcomp_uv := hcomp_eq u v hreach
        have hadj_check := (h u.val u.isLt).2 (posOf u).val (posOf u).isLt
          (posOf v).val (posOf v).isLt
        have hu_get : (compOf u).getD (posOf u).val 0 = u.val := by
          rw [List.getD_eq_getElem _ _ (by rw [hcomp_len]; exact (posOf u).isLt)]
          exact List.getElem_idxOf _
        have hv_get : (compOf u).getD (posOf v).val 0 = v.val := by
          rw [List.getD_eq_getElem _ _ (by rw [hcomp_len]; exact (posOf v).isLt)]
          change (compOf u)[(compOf v).idxOf v.val]'_ = v.val
          simp_rw [hcomp_uv]; exact List.getElem_idxOf _
        change (H₀.adjBool (posOf u).val (posOf v).val =
          G.adjBool ((compOf u).getD (posOf u).val 0)
            ((compOf u).getD (posOf v).val 0)) at hadj_check
        rw [hu_get, hv_get, (H₀.adjBool_eq_true_iff (posOf u) (posOf v)).mpr hadj0] at hadj_check
        exact (G.adjBool_eq_true_iff u v).mp hadj_check.symm
    · intro c a b hab
      let r : Fin G.numVertices :=
        ⟨reps[c.val], List.mem_range.mp (List.mem_filter.mp (List.getElem_mem c.isLt)).1⟩
      exact List.pairwise_iff_getElem.mp (hcomp_sorted r) a.val b.val
        (by rw [hcomp_len]; exact a.isLt) (by rw [hcomp_len]; exact b.isLt) hab
  · rintro ⟨k, e, hadj, hord⟩
    have hreach_e : ∀ u v : Fin G.numVertices, G.toSimpleGraph.Reachable u v ↔
      (e u).1 = (e v).1 := by
      intro u v; constructor
      · intro hr
        obtain ⟨w⟩ := hr
        induction w with
        | nil => rfl
        | cons hab p ih =>
          rename_i a b _
          exact ((hadj a b).mp hab).1.trans ih
      · intro hce
        have hwalk : ∀ a b : Fin H₀.numVertices, H₀.toSimpleGraph.Walk a b →
            G.toSimpleGraph.Reachable (e.symm ((e u).1, a)) (e.symm ((e u).1, b)) := by
          intro a b w
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons hstep p ih =>
            rename_i x y _
            have hxy : G.toSimpleGraph.Adj (e.symm ((e u).1, x)) (e.symm ((e u).1, y)) :=
              (hadj _ _).mpr (by simp [hstep])
            exact hxy.reachable.trans ih
        have hw := hwalk (e u).2 (e v).2 (hConn.preconnected (e u).2 (e v).2).some
        rw [e.symm_apply_apply, hce, e.symm_apply_apply] at hw
        exact hw
    simp only [isFactorBool, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    intro u hu
    let comp := (List.range G.numVertices).filter fun v => eqvGet G.numVertices (reachEqv G) u v
    have hcomp_eq : comp =
      List.ofFn (fun a : Fin H₀.numVertices => (e.symm ((e ⟨u, hu⟩).1, a)).val) := by
      apply list_eq_of_perm_of_pairwise_lt
      · rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
          (List.nodup_ofFn.mpr fun a b h => by
            have := e.symm.injective (Fin.ext h)
            exact (Prod.mk.inj this).2)]
        intro v
        simp only [List.mem_filter, List.mem_range, List.mem_ofFn]
        constructor
        · rintro ⟨hv, hre⟩
          have hce := (hreach_e ⟨u, hu⟩ ⟨v, hv⟩).mp ((hreach_eqv ⟨u, hu⟩ ⟨v, hv⟩).mp hre)
          refine ⟨(e ⟨v, hv⟩).2, ?_⟩
          have : e.symm ((e ⟨u, hu⟩).1, (e ⟨v, hv⟩).2) = ⟨v, hv⟩ := by
            rw [hce]; exact e.symm_apply_apply _
          exact congrArg Fin.val this
        · rintro ⟨a, rfl⟩
          refine ⟨(e.symm ((e ⟨u, hu⟩).1, a)).isLt, (hreach_eqv ⟨u, hu⟩ _).mpr ?_⟩
          exact (hreach_e _ _).mpr (by simp)
      · exact List.pairwise_lt_range.filter _
      · exact List.pairwise_ofFn.mpr fun a b hab => hord (e ⟨u, hu⟩).1 a b hab
    refine ⟨by simp [comp, hcomp_eq], fun a ha b hb => ?_⟩
    change H₀.adjBool a b = G.adjBool (comp.getD a 0) (comp.getD b 0)
    rw [hcomp_eq, List.getD_eq_getElem _ _ (by simp [ha]), List.getD_eq_getElem _ _ (by simp [hb]),
      List.getElem_ofFn, List.getElem_ofFn]
    exact Bool.eq_iff_iff.mpr
      ((H₀.adjBool_eq_true_iff ⟨a, ha⟩ ⟨b, hb⟩).trans
        ((by simpa using (hadj (e.symm ((e ⟨u, hu⟩).1, ⟨a, ha⟩))
          (e.symm ((e ⟨u, hu⟩).1, ⟨b, hb⟩))).symm :
          H₀.toSimpleGraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ ↔
            G.toSimpleGraph.Adj (e.symm ((e ⟨u, hu⟩).1, ⟨a, ha⟩))
              (e.symm ((e ⟨u, hu⟩).1, ⟨b, hb⟩))).trans
          (G.adjBool_eq_true_iff _ _).symm))

/-! ### Single-pass collapsible copy-block core equivalence for `H₀`-factors -/

/-- Test whether `[i, j]` is a collapsible copy-block of an `H₀`-factor `G` (given its
reachability matrix `reach`): `i` and `j` are 0-th vertices of copies, and for every `k < h₀`,
the `k`-th vertices of copies whose 0-th vertex lies in `[i, j]` form a contiguous interval. -/
@[expose]
def isFactorCollapsibleBlockBool (H₀ G : OrderedGraph) (reach : List Bool) (i j : ℕ) : Bool :=
  let n := G.numVertices
  let h₀ := H₀.numVertices
  let comp : ℕ → List ℕ := fun u => (List.range n).filter fun v => eqvGet n reach u v
  decide (i ≤ j) && decide (j < n) &&
    decide ((comp i).getD 0 n = i) && decide ((comp j).getD 0 n = j) &&
    (List.range h₀).all fun k =>
      (List.range n).all fun x => (List.range n).all fun z => (List.range n).all fun y =>
        !(decide ((comp x).getD 0 n = x) && decide (i ≤ x) && decide (x ≤ j) &&
          decide ((comp z).getD 0 n = z) && decide (i ≤ z) && decide (z ≤ j) &&
          decide ((comp x).getD k n ≤ y) && decide (y ≤ (comp z).getD k n)) ||
        (List.range n).any fun w =>
          decide ((comp w).getD 0 n = w) && decide (i ≤ w) && decide (w ≤ j) &&
            decide ((comp w).getD k n = y)

/-- Characterization of `isFactorCollapsibleBlockBool` in explicit guarded form. -/
theorem isFactorCollapsibleBlockBool_eq_and (H₀ G : OrderedGraph) (reach : List Bool) (i j : ℕ) :
    isFactorCollapsibleBlockBool H₀ G reach i j =
      (decide (i ≤ j) && decide (j < G.numVertices) &&
        decide (((List.range G.numVertices).filter fun v =>
          eqvGet G.numVertices reach i v).getD 0 G.numVertices = i) &&
        decide (((List.range G.numVertices).filter fun v =>
          eqvGet G.numVertices reach j v).getD 0 G.numVertices = j) &&
        (List.range H₀.numVertices).all fun k =>
          (List.range G.numVertices).all fun x => (List.range G.numVertices).all fun z =>
            (List.range G.numVertices).all fun y =>
              !(decide (((List.range G.numVertices).filter fun v =>
                  eqvGet G.numVertices reach x v).getD 0 G.numVertices = x) &&
                decide (i ≤ x) && decide (x ≤ j) &&
                decide (((List.range G.numVertices).filter fun v =>
                  eqvGet G.numVertices reach z v).getD 0 G.numVertices = z) &&
                decide (i ≤ z) && decide (z ≤ j) &&
                decide (((List.range G.numVertices).filter fun v =>
                  eqvGet G.numVertices reach x v).getD k G.numVertices ≤ y) &&
                decide (y ≤ ((List.range G.numVertices).filter fun v =>
                  eqvGet G.numVertices reach z v).getD k G.numVertices)) ||
              (List.range G.numVertices).any fun w =>
                decide (((List.range G.numVertices).filter fun v =>
                  eqvGet G.numVertices reach w v).getD 0 G.numVertices = w) &&
                decide (i ≤ w) && decide (w ≤ j) &&
                decide (((List.range G.numVertices).filter fun v =>
                  eqvGet G.numVertices reach w v).getD k G.numVertices = y)) := rfl

/-- Single-pass canonical core equivalence relation on an `H₀`-factor `G`. -/
@[expose]
def factorCoreEqv (H₀ G : OrderedGraph) : List Bool :=
  let n := G.numVertices
  let h₀ := H₀.numVertices
  let reach := reachEqv G
  let comp : ℕ → List ℕ := fun u => (List.range n).filter fun v => eqvGet n reach u v
  mkRel n fun u v =>
    (List.range h₀).any fun k =>
      decide ((comp u).getD k n = u) && decide ((comp v).getD k n = v) &&
        (List.range n).any fun i => (List.range n).any fun j =>
          decide (i ≤ (comp u).getD 0 n) && decide ((comp u).getD 0 n ≤ j) &&
            decide (i ≤ (comp v).getD 0 n) && decide ((comp v).getD 0 n ≤ j) &&
            isFactorCollapsibleBlockBool H₀ G reach i j

/-- Characterization of `factorCoreEqv` in terms of `mkRel`. -/
theorem factorCoreEqv_eq_mkRel (H₀ G : OrderedGraph) :
    factorCoreEqv H₀ G =
      mkRel G.numVertices fun u v =>
        (List.range H₀.numVertices).any fun k =>
          decide (((List.range G.numVertices).filter fun w =>
            eqvGet G.numVertices (reachEqv G) u w).getD k G.numVertices = u) &&
          decide (((List.range G.numVertices).filter fun w =>
            eqvGet G.numVertices (reachEqv G) v w).getD k G.numVertices = v) &&
          (List.range G.numVertices).any fun i => (List.range G.numVertices).any fun j =>
            decide (i ≤ ((List.range G.numVertices).filter fun w =>
              eqvGet G.numVertices (reachEqv G) u w).getD 0 G.numVertices) &&
            decide (((List.range G.numVertices).filter fun w =>
              eqvGet G.numVertices (reachEqv G) u w).getD 0 G.numVertices ≤ j) &&
            decide (i ≤ ((List.range G.numVertices).filter fun w =>
              eqvGet G.numVertices (reachEqv G) v w).getD 0 G.numVertices) &&
            decide (((List.range G.numVertices).filter fun w =>
              eqvGet G.numVertices (reachEqv G) v w).getD 0 G.numVertices ≤ j) &&
            isFactorCollapsibleBlockBool H₀ G (reachEqv G) i j := rfl

/-- Copy rigidity: for a connected ordered core `H₀`, any ordered homomorphism between two
ordered `H₀`-factors maps every copy of `H₀` identically onto a copy of `H₀`. -/
theorem factor_hom_rigid {h₀ : ℕ} {H₀ : SimpleGraph (Fin h₀)}
    (hConn : H₀.Connected) (hCore : IsOrderedCore H₀)
    {V W : Type*} [LinearOrder V] [LinearOrder W] {G : SimpleGraph V} {H : SimpleGraph W}
    {kG kH : ℕ} {eG : V ≃ Fin kG × Fin h₀} {eH : W ≃ Fin kH × Fin h₀}
    (hG_adj : ∀ u v, G.Adj u v ↔ (eG u).1 = (eG v).1 ∧ H₀.Adj (eG u).2 (eG v).2)
    (hG_ord : ∀ c a b, a < b → eG.symm (c, a) < eG.symm (c, b))
    (hH_adj : ∀ u v, H.Adj u v ↔ (eH u).1 = (eH v).1 ∧ H₀.Adj (eH u).2 (eH v).2)
    (hH_ord : ∀ c a b, a < b → eH.symm (c, a) < eH.symm (c, b))
    (f : OrderedHom G H) :
    ∀ c : Fin kG, ∃ c' : Fin kH, ∀ a : Fin h₀, f (eG.symm (c, a)) = eH.symm (c', a) := by
  intro c
  obtain ⟨a₀⟩ := hConn.nonempty
  let c' : Fin kH := (eH (f (eG.symm (c, a₀)))).1
  have hcopy_walk : ∀ a b : Fin h₀, H₀.Walk a b →
      (eH (f (eG.symm (c, a)))).1 = (eH (f (eG.symm (c, b)))).1 := by
    intro a b w
    induction w with
    | nil => rfl
    | cons hstep p ih =>
      rename_i x y _
      have hxy : G.Adj (eG.symm (c, x)) (eG.symm (c, y)) := (hG_adj _ _).mpr (by simp [hstep])
      have hfxy : H.Adj (f (eG.symm (c, x))) (f (eG.symm (c, y))) := f.map_rel' hxy
      exact ((hH_adj _ _).mp hfxy).1.trans ih
  have hcopy : ∀ a : Fin h₀, (eH (f (eG.symm (c, a)))).1 = c' := fun a =>
    hcopy_walk a a₀ (hConn.preconnected a a₀).some
  let gFun : Fin h₀ → Fin h₀ := fun a => (eH (f (eG.symm (c, a)))).2
  have hg_mono : Monotone gFun := by
    intro a b hab
    have hf_le : f (eG.symm (c, a)) ≤ f (eG.symm (c, b)) := by
      apply f.monotone'
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hG_ord c a b hlt)
    by_contra hgt
    have hlt : gFun b < gFun a := lt_of_not_ge hgt
    have hlt_H : eH.symm (c', gFun b) < eH.symm (c', gFun a) := hH_ord c' _ _ hlt
    have ha_eq : eH.symm (c', gFun a) = f (eG.symm (c, a)) := by
      have : (c', gFun a) = eH (f (eG.symm (c, a))) := Prod.ext (hcopy a).symm rfl
      rw [this, eH.symm_apply_apply]
    have hb_eq : eH.symm (c', gFun b) = f (eG.symm (c, b)) := by
      have : (c', gFun b) = eH (f (eG.symm (c, b))) := Prod.ext (hcopy b).symm rfl
      rw [this, eH.symm_apply_apply]
    rw [ha_eq, hb_eq] at hlt_H
    exact not_lt_of_ge hf_le hlt_H
  have hg_adj : ∀ {a b : Fin h₀}, H₀.Adj a b → H₀.Adj (gFun a) (gFun b) := by
    intro a b hab
    have hG_ab : G.Adj (eG.symm (c, a)) (eG.symm (c, b)) := (hG_adj _ _).mpr (by simp [hab])
    exact ((hH_adj _ _).mp (f.map_rel' hG_ab)).2
  let g : OrderedHom H₀ H₀ := ⟨gFun, hg_adj, hg_mono⟩
  have hgid : g = OrderedHom.id H₀ := orderedHom_eq_id_of_surjective g (hCore g)
  refine ⟨c', fun a => ?_⟩
  have hga : gFun a = a := congrArg (fun h : OrderedHom H₀ H₀ => h a) hgid
  have : (c', a) = eH (f (eG.symm (c, a))) := Prod.ext (hcopy a).symm hga.symm
  rw [this, eH.symm_apply_apply]

/-- **Main Factor Core Reduction**: For a fixed connected ordered core `H₀` and any ordered
`H₀`-factor `G`, `G' := quotientGraph G (factorCoreEqv H₀ G)` is an ordered `H₀`-factor, retracts
`G`, and satisfies `HasOrderedHom G H ↔
  HasOrderedSubgraph G' H` for every ordered `H₀`-factor `H`. -/
theorem factorCore_spec {H₀ : OrderedGraph} (hConn : H₀.toSimpleGraph.Connected)
    (hCore : IsOrderedCore H₀.toSimpleGraph) {G : OrderedGraph}
    (hG : IsOrderedFactor H₀.toSimpleGraph G.toSimpleGraph) :
    IsOrderedFactor H₀.toSimpleGraph (quotientGraph G (factorCoreEqv H₀ G)).toSimpleGraph ∧
      ∀ H : OrderedGraph, IsOrderedFactor H₀.toSimpleGraph H.toSimpleGraph →
        (HasOrderedHom G.toSimpleGraph H.toSimpleGraph ↔
          HasOrderedSubgraph (quotientGraph G (factorCoreEqv H₀ G)).toSimpleGraph
            H.toSimpleGraph) := by
  classical
  obtain ⟨kG, eG, hG_adj, hG_ord⟩ := hG
  let n := G.numVertices
  let h₀ := H₀.numVertices
  have hh₀ : 0 < h₀ := by obtain ⟨a₀⟩ := hConn.nonempty; have := a₀.isLt; omega
  let reach := reachEqv G
  let comp : ℕ → List ℕ := fun u => (List.range n).filter fun v => eqvGet n reach u v
  have hreach_e : ∀ u v : Fin n, eqvGet n reach u.val v.val = true ↔ (eG u).1 = (eG v).1 := by
    intro u v
    rw [eqvGet_reachEqv_iff G u v]
    constructor
    · intro hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil => rfl
      | cons hab p ih => rename_i a b _; exact ((hG_adj a b).mp hab).1.trans ih
    · intro hce
      have hwalk : ∀ a b : Fin h₀, H₀.toSimpleGraph.Walk a b →
          G.toSimpleGraph.Reachable (eG.symm ((eG u).1, a)) (eG.symm ((eG u).1, b)) := by
        intro a b w
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | cons hstep p ih =>
          rename_i x y _
          exact (((hG_adj _ _).mpr (by simp [hstep])).reachable).trans ih
      have hw := hwalk (eG u).2 (eG v).2 (hConn.preconnected (eG u).2 (eG v).2).some
      rw [eG.symm_apply_apply, hce, eG.symm_apply_apply] at hw
      exact hw
  have hcomp_eq : ∀ u : Fin n,
      comp u.val = List.ofFn (fun a : Fin h₀ => (eG.symm ((eG u).1, a)).val) := by
    intro u
    apply list_eq_of_perm_of_pairwise_lt
    · rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
        (List.nodup_ofFn.mpr fun a b h => (Prod.mk.inj (eG.symm.injective (Fin.ext h))).2)]
      intro v
      simp only [List.mem_filter, List.mem_range, List.mem_ofFn]
      constructor
      · rintro ⟨hv, hre⟩
        have hce := (hreach_e u ⟨v, hv⟩).mp hre
        refine ⟨(eG ⟨v, hv⟩).2, ?_⟩
        have : eG.symm ((eG u).1, (eG ⟨v, hv⟩).2) = ⟨v, hv⟩ := by
          rw [hce]; exact eG.symm_apply_apply _
        exact congrArg Fin.val this
      · rintro ⟨a, rfl⟩
        exact ⟨(eG.symm ((eG u).1, a)).isLt, (hreach_e u _).mpr (by simp)⟩
    · exact List.pairwise_lt_range.filter _
    · exact List.pairwise_ofFn.mpr fun a b hab => hG_ord (eG u).1 a b hab
  have hcomp_getD : ∀ (u : Fin n) (a : Fin h₀),
      (comp u.val).getD a.val n = (eG.symm ((eG u).1, a)).val := by
    intro u a
    rw [hcomp_eq u, List.getD_eq_getElem _ _ (by simp [a.isLt]), List.getElem_ofFn]
  have hcomp_getD_0 : ∀ u : Fin n, (comp u.val).getD 0 n = (eG.symm ((eG u).1, ⟨0, hh₀⟩)).val :=
    fun u => hcomp_getD u ⟨0, hh₀⟩
  have hfirst_iff : ∀ u : Fin n, (comp u.val).getD 0 n = u.val ↔ (eG u).2 = ⟨0, hh₀⟩ := by
    intro u; rw [hcomp_getD_0 u]; constructor
    · intro h
      have := congrArg (fun x => (eG x).2) (Fin.ext h)
      simpa using this.symm
    · intro h; have : ((eG u).1, ⟨0, hh₀⟩) = eG u := Prod.ext rfl h.symm
      rw [this, eG.symm_apply_apply]
  -- Semantic characterization of `isFactorCollapsibleBlockBool`:
  have hblk_iff : ∀ i j : ℕ, isFactorCollapsibleBlockBool H₀ G reach i j = true ↔
      i ≤ j ∧ j < n ∧
      (∃ hi : i < n, (eG ⟨i, hi⟩).2 = ⟨0, hh₀⟩) ∧
      (∃ hj : j < n, (eG ⟨j, hj⟩).2 = ⟨0, hh₀⟩) ∧
      ∀ (k : Fin h₀) (c₁ c₂ : Fin kG) (y : Fin n),
        i ≤ (eG.symm (c₁, ⟨0, hh₀⟩)).val → (eG.symm (c₁, ⟨0, hh₀⟩)).val ≤ j →
        i ≤ (eG.symm (c₂, ⟨0, hh₀⟩)).val → (eG.symm (c₂, ⟨0, hh₀⟩)).val ≤ j →
        eG.symm (c₁, k) ≤ y → y ≤ eG.symm (c₂, k) →
        i ≤ (eG.symm ((eG y).1, ⟨0, hh₀⟩)).val ∧ (eG.symm ((eG y).1, ⟨0, hh₀⟩)).val ≤ j ∧
          (eG y).2 = k := by
    intro i j
    simp only [isFactorCollapsibleBlockBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, List.any_eq_true]
    simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨⟨hij, hjm⟩, hci⟩, hcj⟩, hall⟩
      have him : i < n := by omega
      have hfi := (hfirst_iff ⟨i, him⟩).mp hci
      have hfj := (hfirst_iff ⟨j, hjm⟩).mp hcj
      refine ⟨hij, hjm, ⟨him, hfi⟩, ⟨hjm, hfj⟩, fun k c₁ c₂ y hc1a hc1b hc2a hc2b hy1 hy2 => ?_⟩
      let x := eG.symm (c₁, ⟨0, hh₀⟩)
      let z := eG.symm (c₂, ⟨0, hh₀⟩)
      have hx0 : (comp x.val).getD 0 n = x.val := (hfirst_iff x).mpr (by simp [x])
      have hz0 : (comp z.val).getD 0 n = z.val := (hfirst_iff z).mpr (by simp [z])
      have hxk : (comp x.val).getD k.val n = (eG.symm (c₁, k)).val := by
        simpa [x] using hcomp_getD x k
      have hzk : (comp z.val).getD k.val n = (eG.symm (c₂, k)).val := by
        simpa [z] using hcomp_getD z k
      have h := hall k.val k.isLt x.val x.isLt z.val z.isLt y.val y.isLt
      dsimp only [comp, n] at hx0 hz0 hxk hzk
      have hc1a' : i ≤ x.val := hc1a
      have hc1b' : x.val ≤ j := hc1b
      have hc2a' : i ≤ z.val := hc2a
      have hc2b' : z.val ≤ j := hc2b
      simp only [hx0, hz0, hc1a', hc1b', hc2a', hc2b', hxk, hzk, Fin.le_iff_val_le_val.mp hy1,
        Fin.le_iff_val_le_val.mp hy2, and_self, not_true_eq_false, false_or] at h
      obtain ⟨w, hw, ⟨⟨⟨hw0, hwi⟩, hwj⟩, hwk⟩⟩ := h
      have hw_first : (eG ⟨w, hw⟩).2 = ⟨0, hh₀⟩ := (hfirst_iff ⟨w, hw⟩).mp hw0
      have hwk' : (eG.symm ((eG ⟨w, hw⟩).1, k)).val = y.val := by
        rw [← hcomp_getD ⟨w, hw⟩ k]; exact hwk
      have hy_eq : y = eG.symm ((eG ⟨w, hw⟩).1, k) := (Fin.ext hwk').symm
      have hey : eG y = ((eG ⟨w, hw⟩).1, k) := by rw [hy_eq, eG.apply_symm_apply]
      have hw_eq : eG.symm ((eG y).1, ⟨0, hh₀⟩) = ⟨w, hw⟩ := by
        rw [hey]; dsimp; rw [← hw_first, eG.symm_apply_apply]
      rw [hw_eq, hey]
      exact ⟨hwi, hwj, rfl⟩
    · rintro ⟨hij, hjm, ⟨him, hfi⟩, ⟨_, hfj⟩, hall⟩
      refine ⟨⟨⟨⟨hij, hjm⟩, (hfirst_iff ⟨i, him⟩).mpr hfi⟩, (hfirst_iff ⟨j, hjm⟩).mpr hfj⟩,
        fun k hk x hx z hz y hy => ?_⟩
      by_cases hcond : (((((((comp x).getD 0 n = x ∧ i ≤ x) ∧ x ≤ j) ∧
          (comp z).getD 0 n = z) ∧ i ≤ z) ∧ z ≤ j) ∧
          (comp x).getD k n ≤ y) ∧ y ≤ (comp z).getD k n
      · right
        obtain ⟨⟨⟨⟨⟨⟨⟨hx0, hxi⟩, hxj⟩, hz0⟩, hzi⟩, hzj⟩, hxy⟩, hyz⟩ := hcond
        have hfx := (hfirst_iff ⟨x, hx⟩).mp hx0
        have hfz := (hfirst_iff ⟨z, hz⟩).mp hz0
        have hx_eq : eG.symm ((eG ⟨x, hx⟩).1, ⟨0, hh₀⟩) = ⟨x, hx⟩ := by
          have : ((eG ⟨x, hx⟩).1, ⟨0, hh₀⟩) = eG ⟨x, hx⟩ := Prod.ext rfl hfx.symm
          rw [this, eG.symm_apply_apply]
        have hz_eq : eG.symm ((eG ⟨z, hz⟩).1, ⟨0, hh₀⟩) = ⟨z, hz⟩ := by
          have : ((eG ⟨z, hz⟩).1, ⟨0, hh₀⟩) = eG ⟨z, hz⟩ := Prod.ext rfl hfz.symm
          rw [this, eG.symm_apply_apply]
        rw [hcomp_getD ⟨x, hx⟩ ⟨k, hk⟩] at hxy
        rw [hcomp_getD ⟨z, hz⟩ ⟨k, hk⟩] at hyz
        obtain ⟨h1, h2, h3⟩ := hall ⟨k, hk⟩ (eG ⟨x, hx⟩).1 (eG ⟨z, hz⟩).1 ⟨y, hy⟩
          (by simpa [hx_eq] using hxi) (by simpa [hx_eq] using hxj)
          (by simpa [hz_eq] using hzi) (by simpa [hz_eq] using hzj) hxy hyz
        let w := eG.symm ((eG ⟨y, hy⟩).1, ⟨0, hh₀⟩)
        refine ⟨w.val, w.isLt, ⟨⟨⟨(hfirst_iff w).mpr (by simp [w]), h1⟩, h2⟩, ?_⟩⟩
        rw [hcomp_getD w ⟨k, hk⟩]; simp only [w, eG.apply_symm_apply]
        have : ((eG ⟨y, hy⟩).1, ⟨k, hk⟩) = eG ⟨y, hy⟩ := Prod.ext rfl h3.symm
        rw [this, eG.symm_apply_apply]
      · left; exact hcond
  -- Block singleton & union lemmas!
  have hblk_single : ∀ c : Fin kG,
      isFactorCollapsibleBlockBool H₀ G reach
        (eG.symm (c, ⟨0, hh₀⟩)).val (eG.symm (c, ⟨0, hh₀⟩)).val = true := by
    intro c
    rw [hblk_iff]
    refine ⟨le_rfl, (eG.symm (c, ⟨0, hh₀⟩)).isLt,
      ⟨(eG.symm (c, ⟨0, hh₀⟩)).isLt, by simp⟩, ⟨(eG.symm (c, ⟨0, hh₀⟩)).isLt, by simp⟩,
      fun k c₁ c₂ y h1 h2 h3 h4 hy1 hy2 => ?_⟩
    have hc1 : eG.symm (c₁, ⟨0, hh₀⟩) = eG.symm (c, ⟨0, hh₀⟩) := Fin.ext (le_antisymm h2 h1)
    have hc2 : eG.symm (c₂, ⟨0, hh₀⟩) = eG.symm (c, ⟨0, hh₀⟩) := Fin.ext (le_antisymm h4 h3)
    have hc1' : c₁ = c := (Prod.mk.inj (eG.symm.injective hc1)).1
    have hc2' : c₂ = c := (Prod.mk.inj (eG.symm.injective hc2)).1
    rw [hc1'] at hy1
    rw [hc2'] at hy2
    have hy : y = eG.symm (c, k) := le_antisymm hy2 hy1
    subst hy; simp
  have hblk_union : ∀ {i₁ j₁ i₂ j₂ : ℕ} {c₀ : Fin kG},
      isFactorCollapsibleBlockBool H₀ G reach i₁ j₁ = true →
      isFactorCollapsibleBlockBool H₀ G reach i₂ j₂ = true →
      i₁ ≤ (eG.symm (c₀, ⟨0, hh₀⟩)).val → (eG.symm (c₀, ⟨0, hh₀⟩)).val ≤ j₁ →
      i₂ ≤ (eG.symm (c₀, ⟨0, hh₀⟩)).val → (eG.symm (c₀, ⟨0, hh₀⟩)).val ≤ j₂ →
      isFactorCollapsibleBlockBool H₀ G reach (min i₁ i₂) (max j₁ j₂) = true := by
    intro i₁ j₁ i₂ j₂ c₀ h1 h2 hc0a hc0b hc0c hc0d
    obtain ⟨hi1, hj1, hfi1, hfj1, hall1⟩ := (hblk_iff i₁ j₁).mp h1
    obtain ⟨hi2, hj2, hfi2, hfj2, hall2⟩ := (hblk_iff i₂ j₂).mp h2
    rw [hblk_iff]
    have hmem : ∀ x, min i₁ i₂ ≤ x → x ≤ max j₁ j₂ → (i₁ ≤ x ∧ x ≤ j₁) ∨ (i₂ ≤ x ∧ x ≤ j₂) := by
      intro x; omega
    refine ⟨by omega, by omega,
      by rcases min_cases i₁ i₂ with ⟨hm, _⟩ | ⟨hm,
        _⟩ <;> [simpa [hm] using hfi1; simpa [hm] using hfi2],
      by rcases max_cases j₁ j₂ with ⟨hm, _⟩ | ⟨hm,
        _⟩ <;> [simpa [hm] using hfj1; simpa [hm] using hfj2],
      fun k c₁ c₂ y ha hb hc hd hy1 hy2 => ?_⟩
    rcases hmem _ ha hb with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hmem _ hc hd with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · obtain ⟨p, q, r⟩ := hall1 k c₁ c₂ y a1 a2 b1 b2 hy1 hy2; exact ⟨by omega, by omega, r⟩
    · rcases le_total y (eG.symm (c₀, k)) with hle | hge
      · obtain ⟨p, q, r⟩ := hall1 k c₁ c₀ y a1 a2 hc0a hc0b hy1 hle; exact ⟨by omega, by omega, r⟩
      · obtain ⟨p, q, r⟩ := hall2 k c₀ c₂ y hc0c hc0d b1 b2 hge hy2; exact ⟨by omega, by omega, r⟩
    · rcases le_total y (eG.symm (c₀, k)) with hle | hge
      · obtain ⟨p, q, r⟩ := hall2 k c₁ c₀ y a1 a2 hc0c hc0d hy1 hle; exact ⟨by omega, by omega, r⟩
      · obtain ⟨p, q, r⟩ := hall1 k c₀ c₂ y hc0a hc0b b1 b2 hge hy2; exact ⟨by omega, by omega, r⟩
    · obtain ⟨p, q, r⟩ := hall2 k c₁ c₂ y a1 a2 b1 b2 hy1 hy2; exact ⟨by omega, by omega, r⟩
  -- Characterize `factorCoreEqv H₀ G`:
  have hfeqv_iff : ∀ u v : Fin n,
      eqvGet n (factorCoreEqv H₀ G) u.val v.val = true ↔
        (eG u).2 = (eG v).2 ∧ ∃ i j,
          i ≤ (eG.symm ((eG u).1, ⟨0, hh₀⟩)).val ∧ (eG.symm ((eG u).1, ⟨0, hh₀⟩)).val ≤ j ∧
          i ≤ (eG.symm ((eG v).1, ⟨0, hh₀⟩)).val ∧ (eG.symm ((eG v).1, ⟨0, hh₀⟩)).val ≤ j ∧
          isFactorCollapsibleBlockBool H₀ G reach i j = true := by
    intro u v
    rw [factorCoreEqv, eqvGet_mkRel u.isLt v.isLt]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, ⟨hu, hv⟩, ⟨i, _, j, _, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hblk⟩⟩⟩
      rw [hcomp_getD u ⟨k, hk⟩] at hu
      rw [hcomp_getD v ⟨k, hk⟩] at hv
      have hu' : (eG u).2 = ⟨k, hk⟩ := by
        have := congrArg (fun x => (eG x).2) (Fin.ext hu); simpa using this.symm
      have hv' : (eG v).2 = ⟨k, hk⟩ := by
        have := congrArg (fun x => (eG x).2) (Fin.ext hv); simpa using this.symm
      rw [hcomp_getD_0 u] at h1 h2; rw [hcomp_getD_0 v] at h3 h4
      exact ⟨hu'.trans hv'.symm, i, j, h1, h2, h3, h4, hblk⟩
    · rintro ⟨hk_eq, i, j, h1, h2, h3, h4, hblk⟩
      obtain ⟨hij, hjm, _, _, _⟩ := (hblk_iff i j).mp hblk
      refine ⟨(eG u).2.val, (eG u).2.isLt, ⟨?_, ?_⟩, i, by omega, j, hjm,
        ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hblk⟩⟩
      · rw [hcomp_getD u (eG u).2]; simp
      · rw [hcomp_getD v (eG u).2, hk_eq]; simp
      · rwa [hcomp_getD_0 u]
      · rwa [hcomp_getD_0 u]
      · rwa [hcomp_getD_0 v]
      · rwa [hcomp_getD_0 v]
  -- `factorCoreEqv H₀ G` is an `IsIntervalEqv` and independent!
  have hisEqv : IsIntervalEqv n (factorCoreEqv H₀ G) := by
    refine ⟨length_mkRel n _, ?_, ?_, ?_, ?_⟩
    · intro u; rw [hfeqv_iff]
      exact ⟨rfl, _, _, le_rfl, le_rfl, le_rfl, le_rfl, hblk_single (eG u).1⟩
    · intro u v h; rw [hfeqv_iff] at h ⊢
      obtain ⟨hk, i, j, h1, h2, h3, h4, hblk⟩ := h
      exact ⟨hk.symm, i, j, h3, h4, h1, h2, hblk⟩
    · intro u v w huv hvw; rw [hfeqv_iff] at huv hvw ⊢
      obtain ⟨hk1, i₁, j₁, hu1, hu2, hv1, hv2, hb1⟩ := huv
      obtain ⟨hk2, i₂, j₂, hv3, hv4, hw1, hw2, hb2⟩ := hvw
      exact ⟨hk1.trans hk2, min i₁ i₂, max j₁ j₂, by omega, by omega, by omega, by omega,
        hblk_union hb1 hb2 hv1 hv2 hv3 hv4⟩
    · intro a b u hab hau hub; rw [hfeqv_iff] at hab ⊢
      obtain ⟨hk, i, j, ha1, ha2, hb1, hb2, hblk⟩ := hab
      obtain ⟨_, _, _, _, hall⟩ := (hblk_iff i j).mp hblk
      have ha_eq : eG.symm ((eG a).1, (eG a).2) = a := eG.symm_apply_apply a
      have hb_eq : eG.symm ((eG b).1, (eG a).2) = b := by rw [hk, eG.symm_apply_apply]
      obtain ⟨hu1, hu2, huk⟩ := hall (eG a).2 (eG a).1 (eG b).1 u ha1 ha2 hb1 hb2
        (by rwa [ha_eq]) (by rwa [hb_eq])
      exact ⟨huk.symm, i, j, ha1, ha2, hu1, hu2, hblk⟩
  have hind : eqvIsIndependent G (factorCoreEqv H₀ G) = true := by
    rw [eqvIsIndependent_eq_true_iff]
    intro u v huv; by_contra htrue
    obtain ⟨hk, _⟩ := (hfeqv_iff u v).mp (Bool.eq_true_of_not_eq_false htrue)
    have h2 := ((hG_adj u v).mp huv).2
    rw [hk] at h2; exact H₀.toSimpleGraph.loopless.irrefl _ h2
  -- Quotient `G' := quotientGraph G (factorCoreEqv H₀ G)` is an `H₀`-factor!
  let G' := quotientGraph G (factorCoreEqv H₀ G)
  -- Block equivalence on copies `Fin kG`: two copies are equivalent iff their 0-th vertices are!
  let rep0 : Fin kG → Fin G'.numVertices := fun c => repOf hisEqv (eG.symm (c, ⟨0, hh₀⟩))
  -- Use `Finset.image rep0 Finset.univ` ordered via `orderIsoOfFin`!
  let blockSet : Finset (Fin G'.numVertices) := Finset.univ.image rep0
  let kB := blockSet.card
  let eB : Fin kB ≃o blockSet := blockSet.orderIsoOfFin rfl
  -- Map `G'` vertices to `Fin kB × Fin h₀`!
  have hrep_coord : ∀ u v : Fin n, repOf hisEqv u = repOf hisEqv v → (eG u).2 = (eG v).2 :=
    fun u v h => ((hfeqv_iff u v).mp ((repOf_eq_iff hisEqv u v).mp h)).1
  have hrep_shift : ∀ u v : Fin n, repOf hisEqv u = repOf hisEqv v →
      ∀ a : Fin h₀, repOf hisEqv (eG.symm ((eG u).1, a)) =
        repOf hisEqv (eG.symm ((eG v).1, a)) := by
    intro u v h a
    obtain ⟨_, i, j, h1, h2, h3, h4, hblk⟩ := (hfeqv_iff u v).mp ((repOf_eq_iff hisEqv u v).mp h)
    exact (repOf_eq_iff hisEqv _ _).mpr ((hfeqv_iff _ _).mpr
      (by simp only [eG.apply_symm_apply, true_and]; exact ⟨i, j, h1, h2, h3, h4, hblk⟩))
  have hrep_surj : Function.Surjective (repOf hisEqv) := fun i =>
    ⟨⟨(eqvReps n (factorCoreEqv H₀ G))[i.val], lt_of_mem_eqvReps (List.getElem_mem i.isLt)⟩,
      repOf_reps hisEqv i⟩
  let qFwd : Fin G'.numVertices → Fin kB × Fin h₀ := fun i =>
    let u := (hrep_surj i).choose
    (eB.symm ⟨rep0 (eG u).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, (eG u).2)
  let qBwd : Fin kB × Fin h₀ → Fin G'.numVertices := fun p =>
    let b0 : Fin G'.numVertices := (eB p.1).val
    let u := (hrep_surj b0).choose
    repOf hisEqv (eG.symm ((eG u).1, p.2))
  have hqBwd_rep0 : ∀ (r : Fin kB) (a : Fin h₀),
      ∃ c : Fin kG, rep0 c = (eB r).val ∧ qBwd (r, a) = repOf hisEqv (eG.symm (c, a)) := by
    intro r a
    obtain ⟨c, hc⟩ := Finset.mem_image.mp (eB r).property
    have hspec := (hrep_surj (eB r).val).choose_spec
    have hshift := hrep_shift _ _ (hspec.trans hc.2.symm) a
    simp only [eG.apply_symm_apply] at hshift
    exact ⟨c, hc.2, by dsimp only [qBwd]; exact hshift⟩
  have hq_left : Function.LeftInverse qBwd qFwd := by
    intro i
    let u := (hrep_surj i).choose
    have hu : repOf hisEqv u = i := (hrep_surj i).choose_spec
    obtain ⟨c, hc, hq⟩ := hqBwd_rep0 (qFwd i).1 (qFwd i).2
    have hrc : rep0 c = rep0 (eG u).1 := by
      have : (eB (qFwd i).1).val = rep0 (eG u).1 := by simp [qFwd, u]
      exact hc.trans this
    have hshift := hrep_shift _ _ hrc (eG u).2
    simp only [eG.apply_symm_apply] at hshift
    have hq' : qBwd (qFwd i) = repOf hisEqv (eG.symm (c, (eG u).2)) := hq
    rw [hq', hshift, eG.symm_apply_apply]
    exact hu
  have hq_right : Function.RightInverse qBwd qFwd := by
    rintro ⟨r, a⟩
    obtain ⟨c, hc, hq⟩ := hqBwd_rep0 r a
    let u := (hrep_surj (qBwd (r, a))).choose
    have hu : repOf hisEqv u = repOf hisEqv (eG.symm (c, a)) :=
      (hrep_surj (qBwd (r, a))).choose_spec.trans hq
    have ha_eq : (eG u).2 = a := by simpa using hrep_coord _ _ hu
    have hc_eq : rep0 (eG u).1 = rep0 c := by
      change repOf hisEqv (eG.symm ((eG u).1, ⟨0, hh₀⟩)) = repOf hisEqv (eG.symm (c, ⟨0, hh₀⟩))
      have := hrep_shift _ _ hu ⟨0, hh₀⟩
      simpa using this
    refine Prod.ext ?_ ha_eq
    change eB.symm ⟨rep0 (eG u).1, _⟩ = r
    have : (⟨rep0 (eG u).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : blockSet) = eB r :=
      Subtype.ext (hc_eq.trans hc)
    rw [this, eB.symm_apply_apply]
  let eQ : Fin G'.numVertices ≃ Fin kB × Fin h₀ := ⟨qFwd, qBwd, hq_left, hq_right⟩
  let copyOfBlock : Fin kB → Fin kG := fun r => (Finset.mem_image.mp (eB r).property).choose
  have hcopy_rep0 : ∀ r : Fin kB, rep0 (copyOfBlock r) = (eB r).val := fun r =>
    (Finset.mem_image.mp (eB r).property).choose_spec.2
  have hqBwd_eq : ∀ (r : Fin kB) (a : Fin h₀),
      qBwd (r, a) = repOf hisEqv (eG.symm (copyOfBlock r, a)) := by
    intro r a
    have hspec := (hrep_surj (eB r).val).choose_spec
    have hshift := hrep_shift _ _ (hspec.trans (hcopy_rep0 r).symm) a
    simp only [eG.apply_symm_apply] at hshift
    dsimp only [qBwd]
    exact hshift
  have hQ_adj : ∀ i j : Fin G'.numVertices,
      G'.toSimpleGraph.Adj i j ↔ (eQ i).1 = (eQ j).1 ∧ H₀.toSimpleGraph.Adj (eQ i).2 (eQ j).2 := by
    intro i j
    rw [quotientGraph_adj_iff hisEqv i j]
    constructor
    · rintro ⟨_, u, v, rfl, rfl, huv⟩
      obtain ⟨hce, hadj0⟩ := (hG_adj u v).mp huv
      have hfst : (eQ (repOf hisEqv u)).1 = (eQ (repOf hisEqv v)).1 := by
        have hu := (hrep_surj (repOf hisEqv u)).choose_spec
        have hv := (hrep_surj (repOf hisEqv v)).choose_spec
        have hu0 := hrep_shift _ _ hu ⟨0, hh₀⟩
        have hv0 := hrep_shift _ _ hv ⟨0, hh₀⟩
        have hsame : rep0 (eG (hrep_surj (repOf hisEqv u)).choose).1 =
            rep0 (eG (hrep_surj (repOf hisEqv v)).choose).1 := by
          simp only [rep0]; rw [hu0, hv0, hce]
        change eB.symm ⟨_, _⟩ = eB.symm ⟨_, _⟩
        exact congrArg eB.symm (Subtype.ext hsame)
      have hsnd_u : (eQ (repOf hisEqv u)).2 = (eG u).2 :=
        hrep_coord _ _ (hrep_surj (repOf hisEqv u)).choose_spec
      have hsnd_v : (eQ (repOf hisEqv v)).2 = (eG v).2 :=
        hrep_coord _ _ (hrep_surj (repOf hisEqv v)).choose_spec
      exact ⟨hfst, by rwa [hsnd_u, hsnd_v]⟩
    · rintro ⟨hfst, hadj0⟩
      let r := (eQ i).1
      let c := copyOfBlock r
      have hi_eq : repOf hisEqv (eG.symm (c, (eQ i).2)) = i := by
        rw [← hqBwd_eq r (eQ i).2]; exact hq_left i
      have hj_eq : repOf hisEqv (eG.symm (c, (eQ j).2)) = j := by
        rw [← hqBwd_eq r (eQ j).2]; dsimp [r]; rw [hfst]; exact hq_left j
      have hne : i ≠ j := fun heq => by
        subst heq; exact H₀.toSimpleGraph.loopless.irrefl _ hadj0
      exact ⟨hne, eG.symm (c, (eQ i).2), eG.symm (c, (eQ j).2), hi_eq, hj_eq,
        (hG_adj _ _).mpr (by simp [hadj0])⟩
  have hQ_ord : ∀ (r : Fin kB) (a b : Fin h₀), a < b → eQ.symm (r, a) < eQ.symm (r, b) := by
    intro r a b hab
    change qBwd (r, a) < qBwd (r, b)
    rw [hqBwd_eq r a, hqBwd_eq r b]
    have hle : repOf hisEqv (eG.symm (copyOfBlock r, a)) ≤
        repOf hisEqv (eG.symm (copyOfBlock r, b)) :=
      repOf_monotone hisEqv (le_of_lt (hG_ord (copyOfBlock r) a b hab))
    refine lt_of_le_of_ne hle fun heq => ?_
    have := hrep_coord _ _ heq
    simp only [eG.apply_symm_apply] at this
    exact ne_of_lt hab this
  have hG'_factor : IsOrderedFactor H₀.toSimpleGraph G'.toSimpleGraph :=
    ⟨kB, eQ, hQ_adj, hQ_ord⟩
  -- Retract embedding `G' ↪ₒ G`: pick copy `copyOfBlock r` for each block `r`!
  let embFun : Fin G'.numVertices → Fin n := fun i => eG.symm (copyOfBlock (eQ i).1, (eQ i).2)
  have hemb_rep : ∀ i, repOf hisEqv (embFun i) = i := fun i => by
    dsimp [embFun]; rw [← hqBwd_eq]; exact hq_left i
  have hemb_strict : StrictMono embFun := by
    intro i j hij; by_contra hge
    have hmon := repOf_monotone hisEqv (le_of_not_gt hge)
    rw [hemb_rep, hemb_rep] at hmon; exact not_lt_of_ge hmon hij
  have hemb_adj : ∀ {i j}, G'.toSimpleGraph.Adj i j →
    G.toSimpleGraph.Adj (embFun i) (embFun j) := by
    intro i j hij
    obtain ⟨hfst, hadj0⟩ := (hQ_adj i j).mp hij
    dsimp [embFun]; rw [hfst]
    exact (hG_adj _ _).mpr (by simp [hadj0])
  let emb : OrderedSubgraphEmb G'.toSimpleGraph G.toSimpleGraph := ⟨embFun, hemb_strict, hemb_adj⟩
  refine ⟨hG'_factor, fun H hH => ?_⟩
  obtain ⟨kH, eH, hH_adj, hH_ord⟩ := hH
  constructor
  · rintro ⟨f⟩
    let f' : OrderedHom G'.toSimpleGraph H.toSimpleGraph := f.comp emb.toOrderedHom
    -- Prove `f'` is injective by taking the full copy-fiber of any colliding pair!
    have hinj : Function.Injective f' := by
      intro a b hab
      by_contra hne
      let g : OrderedHom G.toSimpleGraph H.toSimpleGraph := f'.comp (quotientHom hisEqv hind)
      have hrig_f' := factor_hom_rigid hConn hCore hQ_adj hQ_ord hH_adj hH_ord f'
      have hrig_g := factor_hom_rigid hConn hCore hG_adj hG_ord hH_adj hH_ord g
      obtain ⟨cH_a, hfa_rig⟩ := hrig_f' (eQ a).1
      obtain ⟨cH_b, hfb_rig⟩ := hrig_f' (eQ b).1
      have ha_eq : f' a = eH.symm (cH_a, (eQ a).2) := by
        have := hfa_rig (eQ a).2; rwa [eQ.symm_apply_apply] at this
      have hb_eq : f' b = eH.symm (cH_b, (eQ b).2) := by
        have := hfb_rig (eQ b).2; rwa [eQ.symm_apply_apply] at this
      have hprod := eH.symm.injective (ha_eq.symm.trans (hab.trans hb_eq))
      obtain ⟨hcH_eq, hcoord_eq⟩ := Prod.mk.inj hprod
      subst hcH_eq
      -- Pull back the full copy-fiber of `cH_a` to `G`!
      let w0 : Fin H.numVertices := eH.symm (cH_a, ⟨0, hh₀⟩)
      let B : Finset (Fin n) := Finset.univ.filter fun u =>
        (eG u).2 = ⟨0, hh₀⟩ ∧ g u = w0
      obtain ⟨ua, hua⟩ := hrep_surj a
      obtain ⟨ub, hub⟩ := hrep_surj b
      let ua0 : Fin n := eG.symm ((eG ua).1, ⟨0, hh₀⟩)
      let ub0 : Fin n := eG.symm ((eG ub).1, ⟨0, hh₀⟩)
      have hrig_ua : ∃ c', ∀ k, g (eG.symm ((eG ua).1, k)) = eH.symm (c', k) := hrig_g (eG ua).1
      obtain ⟨c'_a, hc'_a⟩ := hrig_ua
      have hc'_a_eq : c'_a = cH_a := by
        have h1 : g ua = eH.symm (c'_a, (eG ua).2) := by
          have := hc'_a (eG ua).2; rwa [eG.symm_apply_apply] at this
        have h2 : g ua = f' a := by change f' (repOf hisEqv ua) = f' a; rw [hua]
        exact (Prod.mk.inj (eH.symm.injective (h1.symm.trans (h2.trans ha_eq)))).1
      have hua0_B : ua0 ∈ B := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ua0], ?_⟩
        rw [hc'_a ⟨0, hh₀⟩, hc'_a_eq]
      obtain ⟨c'_b, hc'_b⟩ := hrig_g (eG ub).1
      have hc'_b_eq : c'_b = cH_a := by
        have h1 : g ub = eH.symm (c'_b, (eG ub).2) := by
          have := hc'_b (eG ub).2; rwa [eG.symm_apply_apply] at this
        have h2 : g ub = f' b := by change f' (repOf hisEqv ub) = f' b; rw [hub]
        exact (Prod.mk.inj (eH.symm.injective (h1.symm.trans (h2.trans hb_eq)))).1
      have hub0_B : ub0 ∈ B := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ub0], ?_⟩
        rw [hc'_b ⟨0, hh₀⟩, hc'_b_eq]
      let i0 : Fin n := B.min' ⟨ua0, hua0_B⟩
      let j0 : Fin n := B.max' ⟨ub0, hub0_B⟩
      have hi0_B : i0 ∈ B := Finset.min'_mem B _
      have hj0_B : j0 ∈ B := Finset.max'_mem B _
      have hi0_le_j0 : i0 ≤ j0 :=
        le_trans (Finset.min'_le B ua0 hua0_B) (Finset.le_max' B ua0 hua0_B)
      have hB_eq : ∀ c : Fin kG, (i0 ≤ eG.symm (c, ⟨0, hh₀⟩) ∧ eG.symm (c, ⟨0, hh₀⟩) ≤ j0) ↔
          g (eG.symm (c, ⟨0, hh₀⟩)) = w0 := by
        intro c; constructor
        · rintro ⟨h1, h2⟩
          exact le_antisymm ((Finset.mem_filter.mp hj0_B).2.2 ▸ g.monotone' h2)
            ((Finset.mem_filter.mp hi0_B).2.2 ▸ g.monotone' h1)
        · intro hg
          have hmem : eG.symm (c, ⟨0, hh₀⟩) ∈ B :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, hg⟩
          exact ⟨Finset.min'_le B _ hmem, Finset.le_max' B _ hmem⟩
      have hblk : isFactorCollapsibleBlockBool H₀ G reach i0.val j0.val = true := by
        rw [hblk_iff]
        refine ⟨hi0_le_j0, j0.isLt, ⟨i0.isLt, (Finset.mem_filter.mp hi0_B).2.1⟩,
          ⟨j0.isLt, (Finset.mem_filter.mp hj0_B).2.1⟩,
          fun k c₁ c₂ y hc1a hc1b hc2a hc2b hy1 hy2 => ?_⟩
        have hg1 : g (eG.symm (c₁, ⟨0, hh₀⟩)) = w0 := (hB_eq c₁).mp ⟨hc1a, hc1b⟩
        have hg2 : g (eG.symm (c₂, ⟨0, hh₀⟩)) = w0 := (hB_eq c₂).mp ⟨hc2a, hc2b⟩
        obtain ⟨c'1, hc'1⟩ := hrig_g c₁
        obtain ⟨c'2, hc'2⟩ := hrig_g c₂
        have hc'1_eq : c'1 = cH_a :=
          (Prod.mk.inj (eH.symm.injective ((hc'1 ⟨0, hh₀⟩).symm.trans hg1))).1
        have hc'2_eq : c'2 = cH_a :=
          (Prod.mk.inj (eH.symm.injective ((hc'2 ⟨0, hh₀⟩).symm.trans hg2))).1
        have hgy1 : g (eG.symm (c₁, k)) = eH.symm (cH_a, k) := by rw [hc'1 k, hc'1_eq]
        have hgy2 : g (eG.symm (c₂, k)) = eH.symm (cH_a, k) := by rw [hc'2 k, hc'2_eq]
        have hgy : g y = eH.symm (cH_a, k) :=
          le_antisymm (hgy2 ▸ g.monotone' hy2) (hgy1 ▸ g.monotone' hy1)
        obtain ⟨c'y, hc'y⟩ := hrig_g (eG y).1
        have hy_rig : g y = eH.symm (c'y, (eG y).2) := by
          have := hc'y (eG y).2; rwa [eG.symm_apply_apply] at this
        have hpy := Prod.mk.inj (eH.symm.injective (hy_rig.symm.trans hgy))
        have hy0_eq : g (eG.symm ((eG y).1, ⟨0, hh₀⟩)) = w0 := by
          rw [hc'y ⟨0, hh₀⟩, hpy.1]
        have hy_mem := (hB_eq (eG y).1).mpr hy0_eq
        exact ⟨hy_mem.1, hy_mem.2, hpy.2⟩
      have hua_b := (hB_eq (eG ua).1).mpr (by rw [hc'_a ⟨0, hh₀⟩, hc'_a_eq])
      have hub_b := (hB_eq (eG ub).1).mpr (by rw [hc'_b ⟨0, hh₀⟩, hc'_b_eq])
      have hua_coord : (eG ua).2 = (eQ a).2 := by
        have := hrep_coord _ _ ((hrep_surj a).choose_spec.trans hua.symm)
        exact this.symm
      have hub_coord : (eG ub).2 = (eQ b).2 := by
        have := hrep_coord _ _ ((hrep_surj b).choose_spec.trans hub.symm)
        exact this.symm
      have heqv_ab : eqvGet n (factorCoreEqv H₀ G) ua.val ub.val = true :=
        (hfeqv_iff ua ub).mpr ⟨hua_coord.trans (hcoord_eq.trans hub_coord.symm),
          i0.val, j0.val, hua_b.1, hua_b.2, hub_b.1, hub_b.2, hblk⟩
      have hrep_eq : repOf hisEqv ua = repOf hisEqv ub := (repOf_eq_iff hisEqv ua ub).mpr heqv_ab
      rw [hua, hub] at hrep_eq
      exact hne hrep_eq
    exact ⟨⟨f'.toFun, f'.monotone'.strictMono_of_injective hinj, f'.map_rel'⟩⟩
  · rintro ⟨f⟩
    exact ⟨f.toOrderedHom.comp (quotientHom hisEqv hind)⟩

end Papers.arxiv_2511_23093
