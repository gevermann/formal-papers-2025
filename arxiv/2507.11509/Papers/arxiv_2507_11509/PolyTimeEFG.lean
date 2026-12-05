module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.BestDevDP
public import CslibFrontier.Foundations.Data.List.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Computability for Extensive-Form Game Primitives

Proves `ComputableInPolyTime` for rational list sums/products, `NodeSpec.children`,
`EFG.parentFast`, `EFG.rootPathFast`, `EFG.rootNodesFast`, `EFG.isAncestorFast`,
`EFG.playerHistoryFast`, `EFG.chanceReachFast`, `EFG.descendantOfInfoSetFast`,
`EFG.infoSetsDedup`, and `EFG.arityFast`, together with their exact agreement with the
canonical definitions on `TreeValid` / `Valid` games.
-/

public section

namespace Papers.arxiv_2507_11509

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Rational List Products and Sums in Polynomial Time -/

/-- Product of a framed list of rationals is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rat_prod :
    ComputableInPolyTime List.prod (encList encRat) encRat := by
  have hq := fst (encPair (encList encRat) encRat) encRat
  have h := foldlWith_of_bounded_growth (encA := encRat) (encL := encList encRat)
    (encB := encRat) (par := fun l : List ℚ => l) (list := fun l => l)
    (step := fun _ s a => s * a) id' id' (const (1 : ℚ))
    (rat_mul' hq.snd' (snd _ _))
    (growth := fun l => (encList encRat l).length) .self
    (fun l s a ha => by
      have hlen := length_le_encList_of_mem encRat ha
      have hmul := length_encRat_mul_le s a
      omega)
  simpa only [← List.prod_eq_foldl] using h

private theorem rat_list_sum_eq_divInt (qs : List ℚ) :
    qs.sum =
      Rat.divInt ((qs.map fun q => q.num * (((qs.map Rat.den).prod / q.den : ℕ) : ℤ)).sum)
        (((qs.map Rat.den).prod : ℕ) : ℤ) := by
  set d := (qs.map Rat.den).prod
  have hdpos : 0 < d := List.prod_pos (by simp [Rat.pos])
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
  rw [Rat.divInt_eq_div, Int.cast_natCast]
  symm
  rw [div_eq_iff hdQ]
  have hterm : ∀ q ∈ qs, ((q.num * ((d / q.den : ℕ) : ℤ) : ℤ) : ℚ) = q * (d : ℚ) := by
    intro q hq
    have hdvd : q.den ∣ d := List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rw [mul_comm q (d : ℚ)]
    exact (Rat.clearDenom_entry hdvd).symm
  have hcast : (((qs.map fun q => q.num * ((d / q.den : ℕ) : ℤ)).sum : ℤ) : ℚ) =
      (qs.map fun q => q * (d : ℚ)).sum := by
    have hgo : ∀ (l : List ℚ), (∀ q ∈ l, q ∈ qs) →
        (((l.map fun q => q.num * ((d / q.den : ℕ) : ℤ)).sum : ℤ) : ℚ) =
          (l.map fun q => q * (d : ℚ)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add]
        rw [hterm a (hl a (List.mem_cons_self ..)),
          ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    exact hgo qs (fun _ h => h)
  rw [hcast]
  have hmul : ∀ (l : List ℚ), (l.map fun q => q * (d : ℚ)).sum = l.sum * (d : ℚ) := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih => simp [ih, add_mul]
  exact hmul qs

/-- Sum of a framed list of rationals is computable in polynomial time by clearing denominators
once per list. -/
@[fun_prop]
theorem computableInPolyTime_rat_sum :
    ComputableInPolyTime List.sum (encList encRat) encRat := by
  have hd : ComputableInPolyTime (fun qs : List ℚ => (qs.map Rat.den).prod)
      (encList encRat) encNat :=
    binary_prod.comp (map rat_den)
  have hstep : ComputableInPolyTime
      (fun p : List ℚ × ℚ => p.2.num * (((p.1.map Rat.den).prod / p.2.den : ℕ) : ℤ))
      (encPair (encList encRat) encRat) encIntBin := by
    have hfst := fst (encList encRat) encRat
    have hsnd := snd (encList encRat) encRat
    have hd' := hd.comp hfst
    have hqden := rat_den.comp hsnd
    have hdiv : ComputableInPolyTime
        (fun p : List ℚ × ℚ => (p.1.map Rat.den).prod / p.2.den)
        (encPair (encList encRat) encRat) encNat := by fun_prop
    exact intBin_mul' (rat_num.comp hsnd) (intBin_natCast.comp hdiv)
  have hnum : ComputableInPolyTime
      (fun qs : List ℚ => (qs.map fun q => q.num * (((qs.map Rat.den).prod / q.den : ℕ) : ℤ)).sum)
      (encList encRat) encIntBin :=
    intBin_sum.comp (mapWithInput id' hstep)
  have hres : ComputableInPolyTime
      (fun qs : List ℚ =>
        Rat.divInt ((qs.map fun q => q.num * (((qs.map Rat.den).prod / q.den : ℕ) : ℤ)).sum)
          (((qs.map Rat.den).prod : ℕ) : ℤ))
      (encList encRat) encRat :=
    rat_divInt' hnum (intBin_natCast.comp hd)
  exact hres.of_enc_eq fun qs => congrArg encRat (rat_list_sum_eq_divInt qs)

/-! ### Basic `NodeSpec` and `EFG` Field Operations -/

/-- `NodeSpec.children` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nodeSpec_children :
    ComputableInPolyTime NodeSpec.children encNodeSpec (encList encNat) := by
  have h0 : ComputableInPolyTime (fun _ : Unit × List ℚ => ([] : List ℕ))
      (encPair encUnit (encList encRat)) (encList encNat) := const []
  have h1 : ComputableInPolyTime
      (fun p : Unit × List (ℚ × ℕ) => p.2.map Prod.snd)
      (encPair encUnit (encList (encPair encRat encNat))) (encList encNat) :=
    (map (snd encRat encNat)).comp (snd encUnit _)
  have h2 : ComputableInPolyTime
      (fun p : Unit × (ℕ × ℕ × List ℕ) => p.2.2.2)
      (encPair encUnit (encPair encNat (encPair encNat (encList encNat)))) (encList encNat) :=
    (snd encNat (encList encNat)).comp
      ((snd encNat (encPair encNat (encList encNat))).comp (snd encUnit _))
  have helim := (encNodeSpec_elim_polyTime h0 h1 h2).comp
    ((const (encIn := encNodeSpec) ()).prod id')
  exact helim.of_enc_eq fun ns => by cases ns <;> rfl

/-- `EFG.isLeaf` is computable in polynomial time (with unary node index). -/
@[fun_prop]
theorem computableInPolyTime_isLeaf :
    ComputableInPolyTime (fun p : EFG × ℕ => p.1.isLeaf p.2)
      (encPair encEFG encUnary) encBool := by
  have hget : ComputableInPolyTime (fun p : EFG × ℕ => p.1.nodes[p.2]?)
      (encPair encEFG encUnary) (encOption encNodeSpec) :=
    getElem? (encEFG_nodes_polyTime (fst encEFG encUnary)) (snd encEFG encUnary)
  have hbody : ComputableInPolyTime
      (fun q : (EFG × ℕ) × NodeSpec => encNodeSpec_leaf_matches q.2)
      (encPair (encPair encEFG encUnary) encNodeSpec) encBool :=
    encNodeSpec_leaf_matches_polyTime.comp (snd (encPair encEFG encUnary) encNodeSpec)
  have hres := optionElimWithInput (body := fun (_ : EFG × ℕ) ns => encNodeSpec_leaf_matches ns)
    hget (const false) hbody
  refine hres.of_enc_eq fun ⟨G, v⟩ => congrArg encBool ?_
  simp only [EFG.isLeaf_eq]
  cases G.nodes[v]? with
  | none => rfl
  | some ns => cases ns <;> rfl

/-- `EFG.isDecisionOf` is computable in polynomial time (unary node index, binary player and
information set). -/
@[fun_prop]
theorem computableInPolyTime_isDecisionOf :
    ComputableInPolyTime (fun p : EFG × (ℕ × (ℕ × ℕ)) => p.1.isDecisionOf p.2.1 p.2.2.1 p.2.2.2)
      (encPair encEFG (encPair encUnary (encPair encNat encNat))) encBool := by
  let encRest := encPair encUnary (encPair encNat encNat)
  let encIn := encPair encEFG encRest
  have hget : ComputableInPolyTime (fun p : EFG × (ℕ × (ℕ × ℕ)) => p.1.nodes[p.2.1]?)
      encIn (encOption encNodeSpec) :=
    getElem? (encEFG_nodes_polyTime (fst encEFG encRest))
      ((fst encUnary (encPair encNat encNat)).comp (snd encEFG encRest))
  have h0 : ComputableInPolyTime
      (fun _ : (EFG × (ℕ × (ℕ × ℕ))) × List ℚ => false)
      (encPair encIn (encList encRat)) encBool := const false
  have h1 : ComputableInPolyTime
      (fun _ : (EFG × (ℕ × (ℕ × ℕ))) × List (ℚ × ℕ) => false)
      (encPair encIn (encList (encPair encRat encNat))) encBool := const false
  have h2 : ComputableInPolyTime
      (fun r : (EFG × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ × List ℕ) =>
        decide (r.2.1 = r.1.2.2.1) && decide (r.2.2.1 = r.1.2.2.2))
      (encPair encIn (encPair encNat (encPair encNat (encList encNat)))) encBool := by
    have hr1 := fst encIn (encPair encNat (encPair encNat (encList encNat)))
    have hr2 := snd encIn (encPair encNat (encPair encNat (encList encNat)))
    have hp := (fst encNat encNat).comp
      ((snd encUnary (encPair encNat encNat)).comp ((snd encEFG encRest).comp hr1))
    have hI := (snd encNat encNat).comp
      ((snd encUnary (encPair encNat encNat)).comp ((snd encEFG encRest).comp hr1))
    have hd1 := (fst encNat (encPair encNat (encList encNat))).comp hr2
    have hd2 := (fst encNat (encList encNat)).comp
      ((snd encNat (encPair encNat (encList encNat))).comp hr2)
    exact bool_and' (decide_eq' hd1 hp) (decide_eq' hd2 hI)
  have hbody := encNodeSpec_elim_polyTime h0 h1 h2
  have hres := optionElimWithInput
    (body := fun (p : EFG × (ℕ × (ℕ × ℕ))) ns =>
      encNodeSpec_elim ns (fun _ => false) (fun _ => false)
        (fun a => decide (a.1 = p.2.2.1) && decide (a.2.1 = p.2.2.2)))
    hget (const false) hbody
  refine hres.of_enc_eq fun ⟨G, v, p, I⟩ => congrArg encBool ?_
  simp only [EFG.isDecisionOf_eq]
  cases G.nodes[v]? with
  | none => rfl
  | some ns =>
    cases ns with
    | leaf _ => rfl
    | chance _ => rfl
    | decision p' I' edges =>
      simp [encNodeSpec_elim, encNodeSpec_toSum]

/-- `EFG.payoff` is computable in polynomial time (unary node and player indices). -/
@[fun_prop]
theorem computableInPolyTime_payoff :
    ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.1.payoff p.2.1 p.2.2)
      (encPair encEFG (encPair encUnary encUnary)) encRat := by
  let encRest := encPair encUnary encUnary
  let encIn := encPair encEFG encRest
  have hget : ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.1.nodes[p.2.1]?)
      encIn (encOption encNodeSpec) :=
    getElem? (encEFG_nodes_polyTime (fst encEFG encRest))
      ((fst encUnary encUnary).comp (snd encEFG encRest))
  have h0 : ComputableInPolyTime
      (fun r : (EFG × (ℕ × ℕ)) × List ℚ => r.2.getD r.1.2.2 0)
      (encPair encIn (encList encRat)) encRat :=
    listGetDWithInput (snd encIn (encList encRat))
      ((snd encUnary encUnary).comp ((snd encEFG encRest).comp (fst encIn (encList encRat)))) 0
  have h1 : ComputableInPolyTime
      (fun _ : (EFG × (ℕ × ℕ)) × List (ℚ × ℕ) => (0 : ℚ))
      (encPair encIn (encList (encPair encRat encNat))) encRat := const 0
  have h2 : ComputableInPolyTime
      (fun _ : (EFG × (ℕ × ℕ)) × (ℕ × ℕ × List ℕ) => (0 : ℚ))
      (encPair encIn (encPair encNat (encPair encNat (encList encNat)))) encRat := const 0
  have hbody := encNodeSpec_elim_polyTime h0 h1 h2
  have hres := optionElimWithInput
    (body := fun (p : EFG × (ℕ × ℕ)) ns =>
      encNodeSpec_elim ns (fun a => a.getD p.2.2 0) (fun _ => 0) (fun _ => 0))
    hget (const (0 : ℚ)) hbody
  refine hres.of_enc_eq fun ⟨G, v, p⟩ => congrArg encRat ?_
  simp only [EFG.payoff_eq]
  cases G.nodes[v]? with
  | none => rfl
  | some ns => cases ns <;> rfl

/-! ### `EFG.parentFast` and `EFG.rootPathFast` via Course-of-Values Dynamic Programming -/

/-- Check whether node `u` has `v` among its children. -/
@[expose] def parentCheck (G : EFG) (v u : ℕ) : Bool :=
  match G.nodes[u]? with
  | none => false
  | some ns =>
    let cs := ns.children
    decide (cs.idxOf v < cs.length)

/-- Action index of child `v` in node `u`'s child list (or `0` if absent). -/
@[expose] def parentIdx (G : EFG) (v u : ℕ) : ℕ :=
  match G.nodes[u]? with
  | none => 0
  | some ns => ns.children.idxOf v

/-- Polynomial-time parent lookup coinciding with `EFG.parent?` on every `TreeValid` game. -/
@[expose] def EFG.parentFast (G : EFG) (v : ℕ) : Option (ℕ × ℕ) :=
  match (List.range (min v G.nodes.length)).find? (fun u => parentCheck G v u) with
  | none => none
  | some u => some (u, parentIdx G v u)

private theorem parentFast_lt {G : EFG} {v u a : ℕ} (h : G.parentFast v = some (u, a)) :
    u < v := by
  unfold EFG.parentFast at h
  cases hf : (List.range (min v G.nodes.length)).find? (fun w => parentCheck G v w) with
  | none => rw [hf] at h; cases h
  | some w =>
    rw [hf] at h
    have hw := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hwu : w = u := congrArg Prod.fst (Option.some.inj h)
    omega

private theorem parentFast_edge {G : EFG} {v u a : ℕ} (h : G.parentFast v = some (u, a)) :
    ∃ ns, G.nodes[u]? = some ns ∧ a < ns.children.length ∧ ns.children[a]? = some v := by
  unfold EFG.parentFast at h
  cases hf : (List.range (min v G.nodes.length)).find? (fun w => parentCheck G v w) with
  | none => rw [hf] at h; cases h
  | some w =>
    rw [hf] at h
    have hpair := Option.some.inj h
    have hwu : w = u := congrArg Prod.fst hpair
    have ha : parentIdx G v w = a := congrArg Prod.snd hpair
    subst hwu
    have hchk : parentCheck G v w = true := List.find?_some hf
    unfold parentCheck at hchk
    unfold parentIdx at ha
    cases hget : G.nodes[w]? with
    | none => rw [hget] at hchk; cases hchk
    | some ns =>
      rw [hget] at hchk ha
      dsimp only at ha hchk
      have hlt : a < ns.children.length := by rw [← ha]; exact of_decide_eq_true hchk
      refine ⟨ns, rfl, hlt, ?_⟩
      subst ha
      rw [List.getElem?_eq_getElem hlt]
      exact congrArg some (List.getElem_idxOf hlt)

/-- On any `TreeValid` game, `EFG.parentFast` equals `EFG.parent?` for all nodes `v`. -/
theorem EFG.parentFast_eq_parent? {G : EFG} (hT : G.TreeValid) {v : ℕ}
    (hv : v < G.nodes.length) : G.parentFast v = G.parent? v := by
  rcases Nat.eq_zero_or_pos v with rfl | hvpos
  · have h1 : G.parentFast 0 = none := by simp [EFG.parentFast]
    have h2 : G.parent? 0 = none := by
      cases hp : G.parent? 0 with
      | none => rfl
      | some pa => exfalso; have := G.parent?_lt hp; omega
    rw [h1, h2]
  · have hsum1 := hT.2.2 ⟨v, hv⟩ hvpos
    dsimp only at hsum1
    have hpos_ex : ∃ u ∈ List.range G.nodes.length,
        0 < (match G.nodes[u]? with | some ns => ns.children.count v | none => 0) := by
      by_contra hall
      push Not at hall
      have hzero : ((List.range G.nodes.length).map fun u =>
          match G.nodes[u]? with | some ns => ns.children.count v | none => 0).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        exact Nat.le_zero.mp (hall u hu)
      have h01 : (0 : ℕ) = 1 := hzero.symm.trans hsum1
      omega
    obtain ⟨u, hu_mem, hcnt_pos⟩ := hpos_ex
    have hu_lt : u < G.nodes.length := List.mem_range.mp hu_mem
    rw [List.getElem?_eq_getElem hu_lt] at hcnt_pos
    dsimp only at hcnt_pos
    have hv_mem : v ∈ G.nodes[u].children := List.count_pos_iff.mp hcnt_pos
    have hu_lt_v : u < v := (hT.2.1 ⟨u, hu_lt⟩ v hv_mem).1
    have huniq : ∀ (u' : ℕ) (hu' : u' < G.nodes.length), u' ≠ u → v ∉ G.nodes[u'].children := by
      intro u' hu' hne hmem'
      have hpos' : 0 < G.nodes[u'].children.count v := List.count_pos_iff.mpr hmem'
      have hsum_ge : 2 ≤ ((List.range G.nodes.length).map fun w =>
          match G.nodes[w]? with | some ns => ns.children.count v | none => 0).sum := by
        have hmem_pair : ∀ (l : List ℕ) (x y : ℕ) (f : ℕ → ℕ),
            l.Nodup → x ∈ l → y ∈ l → x ≠ y → f x + f y ≤ (l.map f).sum := by
          intro l x y f hnd hx hy hxy
          induction l with
          | nil => cases hx
          | cons hd tl ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hx with rfl | hx'
            · have hy' : y ∈ tl := (List.mem_cons.mp hy).resolve_left (Ne.symm hxy)
              have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := f) hy')
              omega
            · rcases List.mem_cons.mp hy with rfl | hy'
              · have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := f) hx')
                omega
              · have := ih hnd.2 hx' hy'; omega
        have hge := hmem_pair (List.range G.nodes.length) u u'
          (fun w => match G.nodes[w]? with | some ns => ns.children.count v | none => 0)
          List.nodup_range (List.mem_range.mpr hu_lt) (List.mem_range.mpr hu') (Ne.symm hne)
        rw [List.getElem?_eq_getElem hu_lt, List.getElem?_eq_getElem hu'] at hge
        dsimp only at hge
        omega
      have h21 : 2 ≤ 1 := hsum1 ▸ hsum_ge
      omega
    have hidx_lt : G.nodes[u].children.idxOf v < G.nodes[u].children.length :=
      List.idxOf_lt_length_iff.mpr hv_mem
    have hget_v : G.nodes[u].children[G.nodes[u].children.idxOf v] = v :=
      List.getElem_idxOf hidx_lt
    have hpar_eq : G.parent? v = some (u, G.nodes[u].children.idxOf v) := by
      have h := G.parent?_eq_of_child hT (u := ⟨u, hu_lt⟩)
        (a := G.nodes[u].children.idxOf v) hidx_lt
      simp only [Fin.getElem_fin, hget_v] at h
      exact h
    have hfind : (List.range (min v G.nodes.length)).find? (fun w => parentCheck G v w) =
        some u := by
      rw [List.find?_eq_some_iff_append]
      have hmin : u < min v G.nodes.length := Nat.lt_min.mpr ⟨hu_lt_v, hu_lt⟩
      refine ⟨by
        unfold parentCheck
        rw [List.getElem?_eq_getElem hu_lt]
        exact decide_eq_true hidx_lt,
        List.range u, (List.range (min v G.nodes.length - (u + 1))).map (· + (u + 1)), ?_, ?_⟩
      · apply List.ext_getElem
        · simp only [List.length_range, List.length_append, List.length_cons, List.length_map]
          omega
        · intro i hi₁ hi₂
          rw [List.getElem_range]
          by_cases h1 : i < u
          · rw [List.getElem_append_left (by simp [h1]), List.getElem_range]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_range]
            by_cases h2 : i = u
            · subst h2; simp
            · obtain ⟨k, hk⟩ : ∃ k, i - u = k + 1 := ⟨i - u - 1, by omega⟩
              simp only [hk, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
              omega
      · intro w hw
        have hwu : w < u := List.mem_range.mp hw
        have hwlt : w < G.nodes.length := by omega
        unfold parentCheck
        rw [List.getElem?_eq_getElem hwlt]
        have hnotmem := huniq w hwlt (by omega)
        have hge : ¬ G.nodes[w].children.idxOf v < G.nodes[w].children.length := by
          rw [List.idxOf_lt_length_iff]; exact hnotmem
        simp [decide_eq_false hge]
    rw [hpar_eq]
    unfold EFG.parentFast parentIdx
    rw [hfind]
    dsimp only
    rw [List.getElem?_eq_getElem hu_lt]

/-- `EFG.parentFast` is computable in polynomial time (unary node index to optional unary pair). -/
@[fun_prop]
theorem computableInPolyTime_parentFast :
    ComputableInPolyTime (fun p : EFG × ℕ => p.1.parentFast p.2)
      (encPair encEFG encUnary) (encOption (encPair encUnary encUnary)) := by
  let encIn := encPair encEFG encUnary
  have hrange : ComputableInPolyTime (fun p : EFG × ℕ => List.range (min p.2 p.1.nodes.length))
      encIn (encList encUnary) :=
    range.comp (unary_min.comp ((snd encEFG encUnary).prod
      ((length encNodeSpec).comp (encEFG_nodes_polyTime (fst encEFG encUnary)))))
  have hgetNode : ComputableInPolyTime (fun q : (EFG × ℕ) × ℕ => q.1.1.nodes[q.2]?)
      (encPair encIn encUnary) (encOption encNodeSpec) :=
    getElem? (encEFG_nodes_polyTime ((fst encEFG encUnary).comp (fst encIn encUnary)))
      (snd encIn encUnary)
  have hchildren : ComputableInPolyTime
      (fun q : (EFG × ℕ) × ℕ =>
        (q.1.1.nodes[q.2]?).elim [] NodeSpec.children)
      (encPair encIn encUnary) (encList encNat) :=
    optionElimWithInput (body := fun (_ : (EFG × ℕ) × ℕ) ns => ns.children) hgetNode (const [])
      (computableInPolyTime_nodeSpec_children.comp (snd (encPair encIn encUnary) encNodeSpec))
  have hv_bin : ComputableInPolyTime (fun q : (EFG × ℕ) × ℕ => q.1.2)
      (encPair encIn encUnary) encNat :=
    unary_to_binary.comp ((snd encEFG encUnary).comp (fst encIn encUnary))
  have hidx : ComputableInPolyTime (fun q : (EFG × ℕ) × ℕ => parentIdx q.1.1 q.1.2 q.2)
      (encPair encIn encUnary) encUnary := by
    have h := idxOfWithInput hchildren hv_bin
    refine h.of_enc_eq fun ⟨⟨G, v⟩, u⟩ => congrArg encUnary ?_
    unfold parentIdx
    cases G.nodes[u]? <;> rfl
  have hcheck : ComputableInPolyTime (fun q : (EFG × ℕ) × ℕ => parentCheck q.1.1 q.1.2 q.2)
      (encPair encIn encUnary) encBool := by
    have hlen : ComputableInPolyTime
        (fun q : (EFG × ℕ) × ℕ => ((q.1.1.nodes[q.2]?).elim [] NodeSpec.children).length)
        (encPair encIn encUnary) encUnary :=
      (length encNat).comp hchildren
    have hlt := unary_lt' hidx hlen
    refine hlt.of_enc_eq fun ⟨⟨G, v⟩, u⟩ => congrArg encBool ?_
    unfold parentCheck parentIdx
    cases G.nodes[u]? <;> rfl
  have hfind : ComputableInPolyTime
      (fun p : EFG × ℕ =>
        (List.range (min p.2 p.1.nodes.length)).find? (fun u => parentCheck p.1 p.2 u))
      encIn (encOption encUnary) :=
    findWithInput (test := fun (p : EFG × ℕ) u => parentCheck p.1 p.2 u) hrange hcheck
  have hsome : ComputableInPolyTime
      (fun q : (EFG × ℕ) × ℕ => some (q.2, parentIdx q.1.1 q.1.2 q.2))
      (encPair encIn encUnary) (encOption (encPair encUnary encUnary)) :=
    (optionSome (encPair encUnary encUnary)).comp ((snd encIn encUnary).prod hidx)
  have hres := optionElimWithInput
    (body := fun (p : EFG × ℕ) u => some (u, parentIdx p.1 p.2 u))
    hfind (const none) hsome
  refine hres.of_enc_eq fun ⟨G, v⟩ => congrArg (encOption (encPair encUnary encUnary)) ?_
  unfold EFG.parentFast
  cases (List.range (min v G.nodes.length)).find? (fun u => parentCheck G v u) <;> rfl

/-- Course-of-values step computing `EFG.rootPathFast` from the prefix table of shorter paths. -/
@[expose] def rootPathStep (G : EFG) (tbl : List (List (ℕ × ℕ))) : List (ℕ × ℕ) :=
  match G.parentFast tbl.length with
  | none => []
  | some (u, a) => tbl.getD u [] ++ [(u, a)]

/-- Polynomial-time root-to-node path coinciding with `EFG.rootPath` on every `TreeValid` game. -/
@[expose] def EFG.rootPathFast (G : EFG) (v : ℕ) : List (ℕ × ℕ) :=
  List.courseOfValuesVal (rootPathStep G) v

/-- `EFG.rootPathFast v` is empty when `v` has no parent. -/
theorem EFG.rootPathFast_eq_nil_of_none {G : EFG} {v : ℕ} (h : G.parentFast v = none) :
    G.rootPathFast v = [] := by
  unfold EFG.rootPathFast List.courseOfValuesVal rootPathStep
  rw [List.length_courseOfValues, h]

/-- `EFG.rootPathFast v` extends `EFG.rootPathFast u` by `(u, a)` when `parentFast v = some (u, a)`.
-/
theorem EFG.rootPathFast_eq_of_some {G : EFG} {v u a : ℕ} (h : G.parentFast v = some (u, a)) :
    G.rootPathFast v = G.rootPathFast u ++ [(u, a)] := by
  have huv : u < v := parentFast_lt h
  unfold EFG.rootPathFast List.courseOfValuesVal
  conv_lhs => rw [rootPathStep]
  rw [List.length_courseOfValues, h]
  dsimp only
  rw [List.getD_courseOfValues _ _ huv]
  rfl

/-- On any `TreeValid` game, `EFG.rootPathFast` equals `EFG.rootPath` for all nodes `v`. -/
theorem EFG.rootPathFast_eq_rootPath {G : EFG} (hT : G.TreeValid) :
    ∀ v < G.nodes.length, G.rootPathFast v = G.rootPath v := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro hv
    have hpar := G.parentFast_eq_parent? hT hv
    cases hp : G.parentFast v with
    | none =>
      rw [G.rootPathFast_eq_nil_of_none hp, G.rootPath_eq_nil_of_parent_none (hp ▸ hpar.symm)]
    | some pa =>
      rcases pa with ⟨u, a⟩
      have huv : u < v := parentFast_lt hp
      rw [G.rootPathFast_eq_of_some hp, G.rootPath_eq_of_parent (hp ▸ hpar.symm),
        ih u huv (by omega)]

private theorem rootPathFast_entry_bounds (G : EFG) (v : ℕ) :
    (G.rootPathFast v).length ≤ G.nodes.length ∧
    ∀ p ∈ G.rootPathFast v, p.1 < G.nodes.length ∧ p.2 < (encEFG G).length := by
  have haux : ∀ w : ℕ,
      (G.rootPathFast w).length ≤ min w G.nodes.length ∧
      ∀ p ∈ G.rootPathFast w, p.1 < G.nodes.length ∧ p.2 < (encEFG G).length := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      cases hpar : G.parentFast w with
      | none =>
        rw [G.rootPathFast_eq_nil_of_none hpar]
        simp
      | some pa =>
        rcases pa with ⟨u, a⟩
        have huw : u < w := parentFast_lt hpar
        obtain ⟨ns, hns, halt, _⟩ := parentFast_edge hpar
        have hult : u < G.nodes.length := by
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge)] at hns; cases hns
        have hns_mem : ns ∈ G.nodes := by
          rw [List.getElem?_eq_getElem hult] at hns
          rw [← Option.some.inj hns]
          exact List.getElem_mem hult
        have ha_lt : a < (encEFG G).length := by
          have h1 : ns.children.length ≤ (encNodeSpec ns).length := by
            cases ns with
            | leaf _ => simp [NodeSpec.children_leaf]
            | chance edges =>
              simp only [NodeSpec.children_chance, List.length_map]
              have hle := length_le_length_encList (encPair encRat encNat) edges
              have hle2 : (encList (encPair encRat encNat) edges).length ≤
                  (encNodeSpec (.chance edges)).length := by
                change (encList (encPair encRat encNat) edges).length ≤
                  (true :: false :: encList (encPair encRat encNat) edges).length
                simp only [List.length_cons]
                omega
              omega
            | decision p I edges =>
              simp only [NodeSpec.children_decision]
              have hle := length_le_length_encList encNat edges
              have hle2 : (encList encNat edges).length ≤
                  (encNodeSpec (.decision p I edges)).length := by
                change (encList encNat edges).length ≤
                  (true :: true :: (Turing.MultiTapeTM.frame (encNat p) ++
                    (Turing.MultiTapeTM.frame (encNat I) ++ encList encNat edges))).length
                simp only [List.length_cons, List.length_append]
                omega
              omega
          have h2 : (encNodeSpec ns).length ≤ (encList encNodeSpec G.nodes).length :=
            length_le_encList_of_mem encNodeSpec hns_mem
          have h3 : (encList encNodeSpec G.nodes).length ≤ (encEFG G).length :=
            encEFG_nodes_length_le G
          omega
        obtain ⟨ih_len, ih_mem⟩ := ih u huw
        rw [G.rootPathFast_eq_of_some hpar]
        refine ⟨?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]
          omega
        · intro p hp
          rw [List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact ih_mem p hp
          · exact ⟨hult, ha_lt⟩
  exact ⟨(haux v).1.trans (Nat.min_le_right _ _), (haux v).2⟩

private theorem length_enc_rootPathFast_le (G : EFG) (v : ℕ) :
    (encList (encPair encUnary encUnary) (G.rootPathFast v)).length ≤
      (encEFG G).length * (6 * (encEFG G).length + 3) := by
  obtain ⟨hlen, hmem⟩ := rootPathFast_entry_bounds G v
  have hnodes_le : G.nodes.length ≤ (encEFG G).length :=
    (length_le_length_encList encNodeSpec G.nodes).trans (encEFG_nodes_length_le G)
  have helem : ∀ p ∈ G.rootPathFast v,
      (encPair encUnary encUnary p).length ≤ 3 * (encEFG G).length + 1 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hmem p hp
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  calc (encList (encPair encUnary encUnary) (G.rootPathFast v)).length
      ≤ (G.rootPathFast v).length * (2 * (3 * (encEFG G).length + 1) + 1) :=
        length_encList_le (encPair encUnary encUnary) (G.rootPathFast v) helem
    _ ≤ (encEFG G).length * (6 * (encEFG G).length + 3) := by
        have hlen' : (G.rootPathFast v).length ≤ (encEFG G).length := hlen.trans hnodes_le
        have hmul := Nat.mul_le_mul_right (6 * (encEFG G).length + 3) hlen'
        rw [show 2 * (3 * (encEFG G).length + 1) + 1 = 6 * (encEFG G).length + 3 by omega]
        exact hmul

/-- The table `[G.rootPathFast 0, …, G.rootPathFast (G.nodes.length - 1)]` is computable in
polynomial time. -/
theorem computableInPolyTime_rootPathTable :
    ComputableInPolyTime
      (fun G : EFG => List.courseOfValues (rootPathStep G) G.nodes.length)
      encEFG (encList (encList (encPair encUnary encUnary))) := by
  let encPath := encList (encPair encUnary encUnary)
  have hcount : ComputableInPolyTime (fun G : EFG => G.nodes.length) encEFG encUnary :=
    (length encNodeSpec).comp (encEFG_nodes_polyTime id')
  have hstep : ComputableInPolyTime
      (fun p : EFG × List (List (ℕ × ℕ)) => rootPathStep p.1 p.2)
      (encPair encEFG (encList encPath)) encPath := by
    let encP := encPair encEFG (encList encPath)
    have hpar : ComputableInPolyTime
        (fun p : EFG × List (List (ℕ × ℕ)) => p.1.parentFast p.2.length)
        encP (encOption (encPair encUnary encUnary)) :=
      computableInPolyTime_parentFast.comp
        ((fst encEFG (encList encPath)).prod ((length encPath).comp (snd encEFG (encList encPath))))
    have hsome : ComputableInPolyTime
        (fun q : (EFG × List (List (ℕ × ℕ))) × (ℕ × ℕ) =>
          q.1.2.getD q.2.1 [] ++ [q.2])
        (encPair encP (encPair encUnary encUnary)) encPath := by
      have htbl := (snd encEFG (encList encPath)).comp (fst encP (encPair encUnary encUnary))
      have hu := (fst encUnary encUnary).comp (snd encP (encPair encUnary encUnary))
      have hget := listGetDWithInput htbl hu []
      have hsing : ComputableInPolyTime
          (fun q : (EFG × List (List (ℕ × ℕ))) × (ℕ × ℕ) => [q.2])
          (encPair encP (encPair encUnary encUnary)) encPath :=
        (cons (encPair encUnary encUnary)).comp
          ((snd encP (encPair encUnary encUnary)).prod (const []))
      exact (listAppend (encPair encUnary encUnary)).comp (hget.prod hsing)
    have hres := optionElimWithInput
      (body := fun (p : EFG × List (List (ℕ × ℕ))) (ua : ℕ × ℕ) => p.2.getD ua.1 [] ++ [ua])
      hpar (const []) hsome
    exact hres.of_enc_eq fun ⟨G, tbl⟩ => by
      dsimp only [rootPathStep]
      cases G.parentFast tbl.length <;> rfl
  have hbound : PolyBounded (fun G : EFG => (encEFG G).length)
      (fun G : EFG => (encEFG G).length * (6 * (encEFG G).length + 3)) :=
    PolyBounded.self.mul (((PolyBounded.const 6).mul .self).add (.const 3))
  exact courseOfValuesWithInput hcount hstep hbound fun G i _ =>
    length_enc_rootPathFast_le G i

/-- `EFG.rootPathFast` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rootPathFast :
    ComputableInPolyTime (fun p : EFG × ℕ => p.1.rootPathFast p.2)
      (encPair encEFG encUnary) (encList (encPair encUnary encUnary)) := by
  let encPath := encList (encPair encUnary encUnary)
  have hpar := computableInPolyTime_parentFast
  have htbl : ComputableInPolyTime
      (fun p : EFG × ℕ => List.courseOfValues (rootPathStep p.1) p.1.nodes.length)
      (encPair encEFG encUnary) (encList encPath) :=
    computableInPolyTime_rootPathTable.comp (fst encEFG encUnary)
  have hsome : ComputableInPolyTime
      (fun q : (EFG × ℕ) × (ℕ × ℕ) =>
        (List.courseOfValues (rootPathStep q.1.1) q.1.1.nodes.length).getD q.2.1 [] ++ [q.2])
      (encPair (encPair encEFG encUnary) (encPair encUnary encUnary)) encPath := by
    have htbl' := htbl.comp (fst (encPair encEFG encUnary) (encPair encUnary encUnary))
    have hu :=
      (fst encUnary encUnary).comp (snd (encPair encEFG encUnary) (encPair encUnary encUnary))
    have hget := listGetDWithInput htbl' hu []
    have hsing : ComputableInPolyTime
        (fun q : (EFG × ℕ) × (ℕ × ℕ) => [q.2])
        (encPair (encPair encEFG encUnary) (encPair encUnary encUnary)) encPath :=
      (cons (encPair encUnary encUnary)).comp
        ((snd (encPair encEFG encUnary) (encPair encUnary encUnary)).prod (const []))
    exact (listAppend (encPair encUnary encUnary)).comp (hget.prod hsing)
  have hres := optionElimWithInput
    (body := fun (p : EFG × ℕ) (ua : ℕ × ℕ) =>
      (List.courseOfValues (rootPathStep p.1) p.1.nodes.length).getD ua.1 [] ++ [ua])
    hpar (const []) hsome
  refine hres.of_enc_eq fun ⟨G, v⟩ => congrArg encPath ?_
  cases h : G.parentFast v with
  | none => exact G.rootPathFast_eq_nil_of_none h
  | some pa =>
    rcases pa with ⟨u, a⟩
    obtain ⟨_, hns, _, _⟩ := parentFast_edge h
    have hult : u < G.nodes.length := by
      by_contra hge
      rw [List.getElem?_eq_none (not_lt.mp hge)] at hns; cases hns
    dsimp only [Option.elim]
    rw [G.rootPathFast_eq_of_some h, List.getD_courseOfValues _ _ hult]
    rfl

/-! ### Histories, Chance Reach, Information Sets, and Arity -/

/-- Polynomial-time root-to-node vertex list coinciding with `EFG.rootNodes` on `TreeValid`
games. -/
@[expose] def EFG.rootNodesFast (G : EFG) (v : ℕ) : List ℕ :=
  (G.rootPathFast v).map Prod.fst ++ [v]

/-- On any `TreeValid` game, `EFG.rootNodesFast` equals `EFG.rootNodes`. -/
theorem EFG.rootNodesFast_eq_rootNodes {G : EFG} (hT : G.TreeValid) {v : ℕ}
    (hv : v < G.nodes.length) : G.rootNodesFast v = G.rootNodes v := by
  simp [EFG.rootNodesFast, EFG.rootNodes_eq, G.rootPathFast_eq_rootPath hT v hv]

/-- `EFG.rootNodesFast` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_rootNodesFast :
    ComputableInPolyTime (fun p : EFG × ℕ => p.1.rootNodesFast p.2)
      (encPair encEFG encUnary) (encList encUnary) := by
  have hmap := (map (fst encUnary encUnary)).comp computableInPolyTime_rootPathFast
  have hsing : ComputableInPolyTime (fun p : EFG × ℕ => [p.2])
      (encPair encEFG encUnary) (encList encUnary) :=
    (cons encUnary).comp ((snd encEFG encUnary).prod (const []))
  exact (listAppend encUnary).comp (hmap.prod hsing)

/-- Polynomial-time ancestor check coinciding with `EFG.isAncestor` on `TreeValid` games. -/
@[expose] def EFG.isAncestorFast (G : EFG) (u v : ℕ) : Bool :=
  (G.rootNodesFast v).any fun w => decide (w = u)

/-- On any `TreeValid` game, `EFG.isAncestorFast` equals `EFG.isAncestor`. -/
theorem EFG.isAncestorFast_eq_isAncestor {G : EFG} (hT : G.TreeValid) {u v : ℕ}
    (hv : v < G.nodes.length) : G.isAncestorFast u v = G.isAncestor u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [EFG.isAncestorFast, EFG.isAncestor_eq, G.rootNodesFast_eq_rootNodes hT hv,
    List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨w, hw, hwu⟩ => hwu ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩

/-- `EFG.isAncestorFast` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isAncestorFast :
    ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.1.isAncestorFast p.2.1 p.2.2)
      (encPair encEFG (encPair encUnary encUnary)) encBool := by
  let encRest := encPair encUnary encUnary
  let encIn := encPair encEFG encRest
  have hrn : ComputableInPolyTime (fun p : EFG × (ℕ × ℕ) => p.1.rootNodesFast p.2.2)
      encIn (encList encUnary) :=
    computableInPolyTime_rootNodesFast.comp
      ((fst encEFG encRest).prod ((snd encUnary encUnary).comp (snd encEFG encRest)))
  have hpred : ComputableInPolyTime
      (fun q : (EFG × (ℕ × ℕ)) × ℕ => decide (q.2 = q.1.2.1))
      (encPair encIn encUnary) encBool :=
    decide_eq' (snd encIn encUnary)
      ((fst encUnary encUnary).comp ((snd encEFG encRest).comp (fst encIn encUnary)))
  exact anyWithInput (test := fun (p : EFG × (ℕ × ℕ)) w => decide (w = p.2.1)) hrn hpred

/-- Single edge contribution to player `p`'s decision history. -/
@[expose] def playerHistoryStep (G : EFG) (p : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  match G.nodes[e.1]? with
  | some (.decision p' I _) => if p' = p then [(I, e.2)] else []
  | _ => []

/-- Polynomial-time player history coinciding with `EFG.playerHistory` on `TreeValid` games. -/
@[expose] def EFG.playerHistoryFast (G : EFG) (p v : ℕ) : List (ℕ × ℕ) :=
  (G.rootPathFast v).flatMap (playerHistoryStep G p)

/-- On any `TreeValid` game, `EFG.playerHistoryFast` equals `EFG.playerHistory`. -/
theorem EFG.playerHistoryFast_eq_playerHistory {G : EFG} (hT : G.TreeValid) {p v : ℕ}
    (hv : v < G.nodes.length) : G.playerHistoryFast p v = G.playerHistory p v := by
  unfold EFG.playerHistoryFast; simp only [EFG.playerHistory_eq]
  rw [G.rootPathFast_eq_rootPath hT v hv]
  induction G.rootPath v with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨u, a⟩
    simp only [List.filterMap_cons, List.flatMap_cons, playerHistoryStep]
    cases G.nodes[u]? with
    | none => simpa using ih
    | some ns =>
      cases ns with
      | leaf _ => simpa using ih
      | chance _ => simpa using ih
      | decision p' I _ =>
        dsimp only
        split_ifs <;> simp [ih]

private theorem computableInPolyTime_singleton {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun x : α => [x]) enc (encList enc) :=
  (cons enc).comp (id'.prod (const []))

private theorem computableInPolyTime_playerHistoryStep :
    ComputableInPolyTime
      (fun r : (EFG × (ℕ × ℕ)) × (ℕ × ℕ) => playerHistoryStep r.1.1 r.1.2.1 r.2)
      (encPair (encPair encEFG (encPair encNat encUnary)) (encPair encUnary encUnary))
      (encList (encPair encNat encUnary)) := by
  let encRest := encPair encNat encUnary
  let encIn := encPair encEFG encRest
  let encR := encPair encIn (encPair encUnary encUnary)
  let encDec := encPair encNat (encPair encNat (encList encNat))
  let encOut := encList (encPair encNat encUnary)
  have hget : ComputableInPolyTime (fun r : (EFG × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.1.nodes[r.2.1]?)
      encR (encOption encNodeSpec) :=
    getElem?
      (encEFG_nodes_polyTime ((fst encEFG encRest).comp (fst encIn (encPair encUnary encUnary))))
      ((fst encUnary encUnary).comp (snd encIn (encPair encUnary encUnary)))
  have h0 : ComputableInPolyTime
      (fun _ : ((EFG × (ℕ × ℕ)) × (ℕ × ℕ)) × List ℚ => ([] : List (ℕ × ℕ)))
      (encPair encR (encList encRat)) encOut := const []
  have h1 : ComputableInPolyTime
      (fun _ : ((EFG × (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℚ × ℕ) => ([] : List (ℕ × ℕ)))
      (encPair encR (encList (encPair encRat encNat))) encOut := const []
  have h2 : ComputableInPolyTime
      (fun s : ((EFG × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ × List ℕ) =>
        if decide (s.2.1 = s.1.1.2.1) then [(s.2.2.1, s.1.2.2)] else [])
      (encPair encR encDec) encOut := by
    have hs1 := fst encR encDec
    have hs2 := snd encR encDec
    have hp := (fst encNat encUnary).comp
      ((snd encEFG encRest).comp ((fst encIn (encPair encUnary encUnary)).comp hs1))
    have ha := (snd encUnary encUnary).comp ((snd encIn (encPair encUnary encUnary)).comp hs1)
    have hd1 := (fst encNat (encPair encNat (encList encNat))).comp hs2
    have hd2 := (fst encNat (encList encNat)).comp
      ((snd encNat (encPair encNat (encList encNat))).comp hs2)
    have hpair : ComputableInPolyTime
        (fun s : ((EFG × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ × List ℕ) => (s.2.2.1, s.1.2.2))
        (encPair encR encDec) (encPair encNat encUnary) := hd2.prod ha
    have hsing : ComputableInPolyTime
        (fun s : ((EFG × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ × List ℕ) => [(s.2.2.1, s.1.2.2)])
        (encPair encR encDec) encOut :=
      (computableInPolyTime_singleton (encPair encNat encUnary)).comp hpair
    exact ite (decide_eq' hd1 hp) hsing (const [])
  have hbody := encNodeSpec_elim_polyTime h0 h1 h2
  have hres := optionElimWithInput
    (body := fun (r : (EFG × (ℕ × ℕ)) × (ℕ × ℕ)) ns =>
      encNodeSpec_elim ns (fun _ => ([] : List (ℕ × ℕ))) (fun _ => [])
        (fun a => if decide (a.1 = r.1.2.1) then [(a.2.1, r.2.2)] else []))
    hget (const []) hbody
  refine hres.of_enc_eq fun ⟨⟨G, p, v⟩, u, a⟩ => congrArg encOut ?_
  unfold playerHistoryStep
  cases G.nodes[u]? with
  | none => rfl
  | some ns =>
    cases ns with
    | leaf _ => rfl
    | chance _ => rfl
    | decision p' I _ => simp [encNodeSpec_elim, encNodeSpec_toSum]

/-- `EFG.playerHistoryFast` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_playerHistoryFast :
    ComputableInPolyTime (fun q : EFG × (ℕ × ℕ) => q.1.playerHistoryFast q.2.1 q.2.2)
      (encPair encEFG (encPair encNat encUnary)) (encList (encPair encNat encUnary)) := by
  let encRest := encPair encNat encUnary
  let encIn := encPair encEFG encRest
  have hrp : ComputableInPolyTime (fun q : EFG × (ℕ × ℕ) => q.1.rootPathFast q.2.2)
      encIn (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_rootPathFast.comp
      ((fst encEFG encRest).prod ((snd encNat encUnary).comp (snd encEFG encRest)))
  exact flatMapWithInput (f := fun (q : EFG × (ℕ × ℕ)) e => playerHistoryStep q.1 q.2.1 e)
    hrp computableInPolyTime_playerHistoryStep

/-- Chance probability factor along a single edge `(u, a)`. -/
@[expose] def chanceFactor (G : EFG) (e : ℕ × ℕ) : ℚ :=
  match G.nodes[e.1]? with
  | some (.chance edges) => (edges.getD e.2 (0, 0)).1
  | _ => 1

/-- Polynomial-time chance reach probability coinciding with `EFG.chanceReach` on `TreeValid`
games. -/
@[expose] def EFG.chanceReachFast (G : EFG) (v : ℕ) : ℚ :=
  ((G.rootPathFast v).map (chanceFactor G)).prod

theorem EFG.chanceReachFast_eq_chanceReach {G : EFG} (hT : G.TreeValid) {v : ℕ}
    (hv : v < G.nodes.length) : G.chanceReachFast v = G.chanceReach v := by
  unfold EFG.chanceReachFast; simp only [EFG.chanceReach_eq]
  rw [G.rootPathFast_eq_rootPath hT v hv]
  rfl

/-- `EFG.chanceReachFast` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_chanceReachFast :
    ComputableInPolyTime (fun p : EFG × ℕ => p.1.chanceReachFast p.2)
      (encPair encEFG encUnary) encRat := by
  let encIn := encPair encEFG encUnary
  have hrp := computableInPolyTime_rootPathFast
  have hfac : ComputableInPolyTime
      (fun q : (EFG × ℕ) × (ℕ × ℕ) => chanceFactor q.1.1 q.2)
      (encPair encIn (encPair encUnary encUnary)) encRat := by
    let encQ := encPair encIn (encPair encUnary encUnary)
    have hget : ComputableInPolyTime (fun q : (EFG × ℕ) × (ℕ × ℕ) => q.1.1.nodes[q.2.1]?)
        encQ (encOption encNodeSpec) :=
      getElem?
        (encEFG_nodes_polyTime ((fst encEFG encUnary).comp (fst encIn (encPair encUnary encUnary))))
        ((fst encUnary encUnary).comp (snd encIn (encPair encUnary encUnary)))
    have h0 : ComputableInPolyTime
        (fun _ : ((EFG × ℕ) × (ℕ × ℕ)) × List ℚ => (1 : ℚ))
        (encPair encQ (encList encRat)) encRat := const 1
    have h1 : ComputableInPolyTime
        (fun s : ((EFG × ℕ) × (ℕ × ℕ)) × List (ℚ × ℕ) => (s.2.getD s.1.2.2 (0, 0)).1)
        (encPair encQ (encList (encPair encRat encNat))) encRat :=
      (fst encRat encNat).comp (listGetDWithInput (snd encQ (encList (encPair encRat encNat)))
        ((snd encUnary encUnary).comp
          ((snd encIn (encPair encUnary encUnary)).comp
            (fst encQ (encList (encPair encRat encNat)))))
        (0, 0))
    have h2 : ComputableInPolyTime
        (fun _ : ((EFG × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × List ℕ) => (1 : ℚ))
        (encPair encQ (encPair encNat (encPair encNat (encList encNat)))) encRat := const 1
    have hbody := encNodeSpec_elim_polyTime h0 h1 h2
    have hres := optionElimWithInput
      (body := fun (q : (EFG × ℕ) × (ℕ × ℕ)) ns =>
        encNodeSpec_elim ns (fun _ => (1 : ℚ)) (fun a => (a.getD q.2.2 (0, 0)).1) (fun _ => 1))
      hget (const (1 : ℚ)) hbody
    refine hres.of_enc_eq fun ⟨⟨G, v⟩, u, a⟩ => congrArg encRat ?_
    unfold chanceFactor
    cases G.nodes[u]? with
    | none => rfl
    | some ns => cases ns <;> rfl
  exact computableInPolyTime_rat_prod.comp
    (mapWithInput (f := fun (p : EFG × ℕ) e => chanceFactor p.1 e) hrp hfac)

/-- Polynomial-time descendant-of-information-set check coinciding with `EFG.descendantOfInfoSet`
on `TreeValid` games. -/
@[expose] def EFG.descendantOfInfoSetFast (G : EFG) (p I v : ℕ) : Bool :=
  (G.rootNodesFast v).any fun u => G.isDecisionOf u p I

theorem EFG.descendantOfInfoSetFast_eq {G : EFG} (hT : G.TreeValid) {p I v : ℕ}
    (hv : v < G.nodes.length) : G.descendantOfInfoSetFast p I v = G.descendantOfInfoSet p I v := by
  simp [EFG.descendantOfInfoSetFast, EFG.descendantOfInfoSet_eq, G.rootNodesFast_eq_rootNodes hT hv]

/-- `EFG.descendantOfInfoSetFast` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_descendantOfInfoSetFast :
    ComputableInPolyTime
      (fun q : EFG × (ℕ × (ℕ × ℕ)) => q.1.descendantOfInfoSetFast q.2.1 q.2.2.1 q.2.2.2)
      (encPair encEFG (encPair encNat (encPair encNat encUnary))) encBool := by
  let encRest := encPair encNat (encPair encNat encUnary)
  let encIn := encPair encEFG encRest
  have hrn : ComputableInPolyTime (fun q : EFG × (ℕ × (ℕ × ℕ)) => q.1.rootNodesFast q.2.2.2)
      encIn (encList encUnary) :=
    computableInPolyTime_rootNodesFast.comp
      ((fst encEFG encRest).prod
        ((snd encNat encUnary).comp
          ((snd encNat (encPair encNat encUnary)).comp (snd encEFG encRest))))
  have hdec : ComputableInPolyTime
      (fun r : (EFG × (ℕ × (ℕ × ℕ))) × ℕ => r.1.1.isDecisionOf r.2 r.1.2.1 r.1.2.2.1)
      (encPair encIn encUnary) encBool := by
    have hG := (fst encEFG encRest).comp (fst encIn encUnary)
    have hrest := (snd encEFG encRest).comp (fst encIn encUnary)
    have hp := (fst encNat (encPair encNat encUnary)).comp hrest
    have hI := (fst encNat encUnary).comp ((snd encNat (encPair encNat encUnary)).comp hrest)
    have hu := snd encIn encUnary
    have h := computableInPolyTime_isDecisionOf.comp' (hG.prod (hu.prod (hp.prod hI)))
    dsimp only at h
    exact h
  exact anyWithInput
    (test := fun (q : EFG × (ℕ × (ℕ × ℕ))) u => q.1.isDecisionOf u q.2.1 q.2.2.1) hrn hdec

/-- Singleton list `[I]` if `ns` is a decision node of player `p` at info set `I`, else `[]`. -/
@[expose] def infoSetOfNode (p : ℕ) (ns : NodeSpec) : List ℕ :=
  match ns with
  | .decision p' I _ => if p' = p then [I] else []
  | _ => []

/-- Duplicate-free list of information-set identifiers belonging to player `p`, preserving first
occurrence order. -/
@[expose] def EFG.infoSetsDedup (G : EFG) (p : ℕ) : List ℕ :=
  (G.nodes.flatMap (infoSetOfNode p)).eraseDupsBy (fun a b => decide (a = b))

theorem EFG.mem_infoSetsDedup_iff (G : EFG) (p I : ℕ) :
    I ∈ G.infoSetsDedup p ↔ I ∈ G.infoSetsList p := by
  unfold EFG.infoSetsDedup
  rw [List.mem_eraseDupsBy_eq, List.mem_flatMap, G.mem_infoSetsList_iff]
  constructor
  · rintro ⟨ns, hns, hI⟩
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hns
    cases hnv : G.nodes[v] with
    | leaf _ => simp [hnv, infoSetOfNode] at hI
    | chance _ => simp [hnv, infoSetOfNode] at hI
    | decision p' I' edges =>
      simp only [hnv, infoSetOfNode] at hI
      split_ifs at hI with hp
      · simp only [List.mem_singleton] at hI
        exact ⟨⟨v, hv⟩, edges, by simpa [Fin.getElem_fin, hp, hI] using hnv⟩
      · cases hI
  · rintro ⟨v, edges, hv⟩
    exact ⟨.decision p I edges, hv ▸ List.getElem_mem v.2, by simp [infoSetOfNode]⟩

theorem EFG.nodup_infoSetsDedup (G : EFG) (p : ℕ) : (G.infoSetsDedup p).Nodup := by
  unfold EFG.infoSetsDedup
  exact List.nodup_eraseDupsBy_eq _

/-- `EFG.infoSetsDedup` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_infoSetsDedup :
    ComputableInPolyTime (fun p : EFG × ℕ => p.1.infoSetsDedup p.2)
      (encPair encEFG encNat) (encList encNat) := by
  let encIn := encPair encEFG encNat
  have hstep : ComputableInPolyTime
      (fun q : (EFG × ℕ) × NodeSpec => infoSetOfNode q.1.2 q.2)
      (encPair encIn encNodeSpec) (encList encNat) := by
    have h0 : ComputableInPolyTime (fun _ : (EFG × ℕ) × List ℚ => ([] : List ℕ))
        (encPair encIn (encList encRat)) (encList encNat) := const []
    have h1 : ComputableInPolyTime (fun _ : (EFG × ℕ) × List (ℚ × ℕ) => ([] : List ℕ))
        (encPair encIn (encList (encPair encRat encNat))) (encList encNat) := const []
    have h2 : ComputableInPolyTime
        (fun s : (EFG × ℕ) × (ℕ × ℕ × List ℕ) =>
          if decide (s.2.1 = s.1.2) then [s.2.2.1] else [])
        (encPair encIn (encPair encNat (encPair encNat (encList encNat)))) (encList encNat) := by
      let encDec := encPair encNat (encPair encNat (encList encNat))
      have hs1 := fst encIn encDec
      have hs2 := snd encIn encDec
      have hp := (snd encEFG encNat).comp hs1
      have hd1 := (fst encNat (encPair encNat (encList encNat))).comp hs2
      have hd2 := (fst encNat (encList encNat)).comp
        ((snd encNat (encPair encNat (encList encNat))).comp hs2)
      have hsing : ComputableInPolyTime
          (fun s : (EFG × ℕ) × (ℕ × ℕ × List ℕ) => [s.2.2.1])
          (encPair encIn encDec) (encList encNat) :=
        (cons encNat).comp (hd2.prod (const []))
      exact ite (decide_eq' hd1 hp) hsing (const [])
    have helim := encNodeSpec_elim_polyTime h0 h1 h2
    exact helim.of_enc_eq fun ⟨⟨G, p⟩, ns⟩ => by
      cases ns with
      | leaf _ => rfl
      | chance _ => rfl
      | decision p' I _ => simp [infoSetOfNode, encNodeSpec_elim, encNodeSpec_toSum]
  have hflat := flatMapWithInput (f := fun (p : EFG × ℕ) ns => infoSetOfNode p.2 ns)
    (encEFG_nodes_polyTime (fst encEFG encNat)) hstep
  have hcmp : ComputableInPolyTime
      (fun q : ((EFG × ℕ) × ℕ) × ℕ => decide (q.1.2 = q.2))
      (encPair (encPair encIn encNat) encNat) encBool :=
    decide_eq' ((snd encIn encNat).comp (fst (encPair encIn encNat) encNat))
      (snd (encPair encIn encNat) encNat)
  exact eraseDupsByWithInput (r := fun (_ : EFG × ℕ) a b => decide (a = b)) hflat hcmp

/-- Predicate testing whether a node specification is a decision node for `(p, I)`. -/
@[expose] def arityMatchPred (p I : ℕ) (ns : NodeSpec) : Bool :=
  match ns with
  | .decision p' I' _ => decide (p' = p ∧ I' = I)
  | _ => false

/-- Number of outgoing actions of a decision node, or `0` for non-decision nodes. -/
@[expose] def arityOfNode (ns : NodeSpec) : ℕ :=
  match ns with
  | .decision _ _ edges => edges.length
  | _ => 0

/-- Polynomial-time action arity lookup coinciding with `EFG.arity` on every `Valid` game at any
information set of player `p`. -/
@[expose] def EFG.arityFast (G : EFG) (p I : ℕ) : ℕ :=
  match G.nodes.find? (arityMatchPred p I) with
  | none => 0
  | some ns => arityOfNode ns

/-- On a `Valid` game, `EFG.arityFast p I` equals `EFG.arity p I` for every `I ∈ G.infoSetsList p`.
-/
theorem EFG.arityFast_eq_arity {G : EFG} (hG : G.Valid) {p I : ℕ}
    (hI : I ∈ G.infoSetsList p) : G.arityFast p I = G.arity p I := by
  unfold EFG.arityFast
  cases hf : G.nodes.find? (arityMatchPred p I) with
  | none =>
    exfalso
    rw [G.mem_infoSetsList_iff] at hI
    obtain ⟨v, edges, hv⟩ := hI
    have hfalse := List.find?_eq_none.mp hf (G.nodes[v]) (List.getElem_mem v.2)
    rw [hv] at hfalse
    simp [arityMatchPred] at hfalse
  | some ns =>
    have hmem : ns ∈ G.nodes := List.mem_of_find?_eq_some hf
    have hpred : arityMatchPred p I ns = true := List.find?_some hf
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hmem
    cases hnv : G.nodes[v] with
    | leaf _ => rw [hnv] at hpred; simp [arityMatchPred] at hpred
    | chance _ => rw [hnv] at hpred; simp [arityMatchPred] at hpred
    | decision p' I' edges =>
      rw [hnv] at hpred
      simp only [arityMatchPred, decide_eq_true_eq] at hpred
      rcases hpred with ⟨rfl, rfl⟩
      simpa only [arityOfNode] using (G.arity_eq_of_decision hG (v := ⟨v, hv⟩) hnv).symm

/-- `EFG.arityFast` is computable in polynomial time (unary output since it is a list length). -/
@[fun_prop]
theorem computableInPolyTime_arityFast :
    ComputableInPolyTime (fun q : EFG × (ℕ × ℕ) => q.1.arityFast q.2.1 q.2.2)
      (encPair encEFG (encPair encNat encNat)) encUnary := by
  let encRest := encPair encNat encNat
  let encIn := encPair encEFG encRest
  have hpred : ComputableInPolyTime
      (fun r : (EFG × (ℕ × ℕ)) × NodeSpec => arityMatchPred r.1.2.1 r.1.2.2 r.2)
      (encPair encIn encNodeSpec) encBool := by
    have h0 : ComputableInPolyTime (fun _ : (EFG × (ℕ × ℕ)) × List ℚ => false)
        (encPair encIn (encList encRat)) encBool := const false
    have h1 : ComputableInPolyTime (fun _ : (EFG × (ℕ × ℕ)) × List (ℚ × ℕ) => false)
        (encPair encIn (encList (encPair encRat encNat))) encBool := const false
    have h2 : ComputableInPolyTime
        (fun s : (EFG × (ℕ × ℕ)) × (ℕ × ℕ × List ℕ) =>
          decide (s.2.1 = s.1.2.1) && decide (s.2.2.1 = s.1.2.2))
        (encPair encIn (encPair encNat (encPair encNat (encList encNat)))) encBool := by
      let encDec := encPair encNat (encPair encNat (encList encNat))
      have hs1 := fst encIn encDec
      have hs2 := snd encIn encDec
      have hp := (fst encNat encNat).comp ((snd encEFG encRest).comp hs1)
      have hI := (snd encNat encNat).comp ((snd encEFG encRest).comp hs1)
      have hd1 := (fst encNat (encPair encNat (encList encNat))).comp hs2
      have hd2 := (fst encNat (encList encNat)).comp
        ((snd encNat (encPair encNat (encList encNat))).comp hs2)
      exact bool_and' (decide_eq' hd1 hp) (decide_eq' hd2 hI)
    have helim := encNodeSpec_elim_polyTime h0 h1 h2
    exact helim.of_enc_eq fun ⟨⟨G, p, I⟩, ns⟩ => by
      cases ns with
      | leaf _ => rfl
      | chance _ => rfl
      | decision p' I' edges => simp [arityMatchPred, encNodeSpec_elim, encNodeSpec_toSum]
  have hfind := findWithInput
    (test := fun (q : EFG × (ℕ × ℕ)) ns => arityMatchPred q.2.1 q.2.2 ns)
    (encEFG_nodes_polyTime (fst encEFG encRest)) hpred
  have hlen : ComputableInPolyTime
      (fun r : (EFG × (ℕ × ℕ)) × NodeSpec => arityOfNode r.2)
      (encPair encIn encNodeSpec) encUnary := by
    have h0 : ComputableInPolyTime (fun _ : (EFG × (ℕ × ℕ)) × List ℚ => (0 : ℕ))
        (encPair encIn (encList encRat)) encUnary := const 0
    have h1 : ComputableInPolyTime (fun _ : (EFG × (ℕ × ℕ)) × List (ℚ × ℕ) => (0 : ℕ))
        (encPair encIn (encList (encPair encRat encNat))) encUnary := const 0
    have h2 : ComputableInPolyTime
        (fun s : (EFG × (ℕ × ℕ)) × (ℕ × ℕ × List ℕ) => s.2.2.2.length)
        (encPair encIn (encPair encNat (encPair encNat (encList encNat)))) encUnary :=
      (length encNat).comp ((snd encNat (encList encNat)).comp
        ((snd encNat (encPair encNat (encList encNat))).comp
          (snd encIn (encPair encNat (encPair encNat (encList encNat))))))
    have helim := encNodeSpec_elim_polyTime h0 h1 h2
    exact helim.of_enc_eq fun ⟨_, ns⟩ => by cases ns <;> rfl
  have hres := optionElimWithInput (body := fun (_ : EFG × (ℕ × ℕ)) ns => arityOfNode ns)
    hfind (const (0 : ℕ)) hlen
  refine hres.of_enc_eq fun ⟨G, p, I⟩ => congrArg encUnary ?_
  unfold EFG.arityFast
  cases G.nodes.find? (arityMatchPred p I) <;> rfl

/-- Characterization of `infoSetOfNode` on a leaf node. -/
theorem infoSetOfNode_leaf (p : ℕ) (ps : List ℚ) : infoSetOfNode p (.leaf ps) = [] := rfl

/-- Characterization of `infoSetOfNode` on a chance node. -/
theorem infoSetOfNode_chance (p : ℕ) (edges : List (ℚ × ℕ)) :
    infoSetOfNode p (.chance edges) = [] := rfl

/-- Characterization of `infoSetOfNode` on a decision node. -/
theorem infoSetOfNode_decision (p p' I : ℕ) (edges : List ℕ) :
    infoSetOfNode p (.decision p' I edges) = if p' = p then [I] else [] := rfl

/-- Characterization of `EFG.infoSetsDedup`. -/
theorem EFG.infoSetsDedup_eq (G : EFG) (p : ℕ) :
    G.infoSetsDedup p = (G.nodes.flatMap (infoSetOfNode p)).eraseDupsBy (fun a b => decide (a =
      b)) :=
  rfl

end Papers.arxiv_2507_11509
