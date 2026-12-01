import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace ChordalRhombus8

abbrev V := Fin 8
abbrev E := Fin 28
abbrev Sub := Fin 256
abbrev Graph := E → Bool

def left (e : E) : V :=
  ([0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,3,3,3,3,4,4,4,5,5,6] : List V).getD e.val 0
def right (e : E) : V :=
  ([1,2,3,4,5,6,7,2,3,4,5,6,7,3,4,5,6,7,4,5,6,7,5,6,7,6,7,7] : List V).getD e.val 0

def edgeId (u v : V) : E :=
  let x := min u.val v.val
  let y := max u.val v.val
  ⟨(x*(15-x)/2 + (y-x-1)) % 28, Nat.mod_lt _ (by decide)⟩
def adj (g : Graph) (u v : V) : Bool := u != v && g (edgeId u v)

theorem edgeId_covers : ∀ u v : V, u < v →
    left (edgeId u v) = u ∧ right (edgeId u v) = v := by decide
theorem edgeId_index : ∀ e : E, left e < right e ∧ edgeId (left e) (right e) = e := by decide

def graph (w : ℕ) : Graph := fun e => w.testBit e.val

def a : Graph := graph 33964989
def b : Graph := graph 89205824
def z : Graph := graph 282573
def w : Graph := graph 89334848
def t : Graph := graph 122759216

def mem (s : Sub) (v : V) : Bool := s.val.testBit v.val
def inside (s : Sub) (e : E) : Bool := mem s (left e) && mem s (right e)
def cliq (g : Graph) (s : Sub) : Prop :=
  ∀ e : E, inside s e = true → g e = true
instance (g : Graph) (s : Sub) : Decidable (cliq g s) := by
  unfold cliq
  infer_instance
def c (g : Graph) (s : Sub) : ℕ :=
  if (∃ e : E, inside s e = true) ∧ cliq g s then 1 else 0
def bit (b : Bool) : ℕ := if b then 1 else 0
def pairCoord (e : E) : Sub :=
  ⟨(2^(left e).val+2^(right e).val)%256, Nat.mod_lt _ (by decide)⟩
lemma pair_inside : ∀ e f : E, inside (pairCoord e) f = true ↔ f = e := by decide
lemma c_pair (g : Graph) (e : E) : c g (pairCoord e) = bit (g e) := by
  have hc : cliq g (pairCoord e) ↔ g e = true := by
    constructor
    · intro h; exact h e ((pair_inside e e).2 rfl)
    · intro h f hf; simpa [(pair_inside e f).1 hf] using h
  have he : ∃ f, inside (pairCoord e) f = true := ⟨e,(pair_inside e e).2 rfl⟩
  by_cases hh : g e = true <;> simp [c, he, hc, bit, hh]
lemma c_range (g : Graph) (s : Sub) : c g s = 0 ∨ c g s = 1 := by
  unfold c; split <;> simp_all
lemma c_has (g : Graph) (s : Sub) (e : E) (hs : inside s e = true) (h : c g s = 1) :
    g e = true := by
  unfold c at h
  split at h
  · rename_i hp
    exact hp.2 e hs
  · contradiction

/-- Hereditary simplicial-vertex characterization of chordality. -/
def Chordal (g : Graph) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ x ∈ s, ∀ y ∈ s, ∀ j ∈ s,
    y ≠ j → adj g x y = true → adj g x j = true → adj g y j = true

def PEO (g : Graph) (r : V → ℕ) : Prop :=
  ∀ x y j : V, y ≠ j → r x < r y → r x < r j →
    adj g x y = true → adj g x j = true → adj g y j = true

lemma of_order (g : Graph) (r : V → ℕ) (hr : Function.Injective r) (hp : PEO g r) :
    Chordal g := by
  intro s hs
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image s r hs
  refine ⟨x,hx,?_⟩
  intro y hy j hj hne hxy hxj
  have h1 : x ≠ y := by intro h; subst y; simp [adj] at hxy
  have h2 : x ≠ j := by intro h; subst j; simp [adj] at hxj
  exact hp x y j hne (lt_of_le_of_ne (hmin y hy) (fun e => h1 (hr e)))
    (lt_of_le_of_ne (hmin j hj) (fun e => h2 (hr e))) hxy hxj

def rank (r : List ℕ) : V → ℕ := fun i => r.getD i.val 0

lemma a_chordal : Chordal a := by
  apply of_order a (rank [3,4,6,0,5,1,2,7])
  · change ∀ i j : V, rank [3,4,6,0,5,1,2,7] i = rank [3,4,6,0,5,1,2,7] j → i = j
    decide
  · unfold PEO
    decide

lemma b_chordal : Chordal b := by
  apply of_order b (rank [0,5,1,2,3,6,4,7])
  · change ∀ i j : V, rank [0,5,1,2,3,6,4,7] i = rank [0,5,1,2,3,6,4,7] j → i = j
    decide
  · unfold PEO
    decide

lemma z_chordal : Chordal z := by
  apply of_order z (rank [6,5,0,1,2,3,4,7])
  · change ∀ i j : V, rank [6,5,0,1,2,3,4,7] i = rank [6,5,0,1,2,3,4,7] j → i = j
    decide
  · unfold PEO
    decide

lemma w_chordal : Chordal w := by
  apply of_order w (rank [0,1,6,2,3,4,5,7])
  · change ∀ i j : V, rank [0,1,6,2,3,4,5,7] i = rank [0,1,6,2,3,4,5,7] j → i = j
    decide
  · unfold PEO
    decide

lemma t_chordal : Chordal t := by
  apply of_order t (rank [0,1,2,3,4,6,5,7])
  · change ∀ i j : V, rank [0,1,2,3,4,6,5,7] i = rank [0,1,2,3,4,6,5,7] j → i = j
    decide
  · unfold PEO
    decide

theorem sum_identity : ∀ s : Sub, c z s + c w s + c t s = c a s + 2*c b s := by decide


def SumOK (g h : Graph) : Prop :=
  ∀ s, c g s + c h s = c a s + c b s

lemma link_to_clique (g h : Graph) (H : SumOK g h) (s : Sub) (e : E)
    (hs : inside s e = true) (hcl : c a s + c b s = 1)
    (hed : c a (pairCoord e) + c b (pairCoord e) = 1) :
    bit (g e) = c g s := by
  have h1 := H s
  have h2 := H (pairCoord e)
  rw [hcl] at h1
  rw [hed, c_pair, c_pair] at h2
  rcases c_range g s with hh|hh
  · have hh2 : c h s = 1 := by omega
    have hb := c_has h s e hs hh2
    rw [hb] at h2
    rw [hh]
    cases ge : g e <;> simp_all [bit]
  · have hg := c_has g s e hs hh
    simp [hg, bit, hh]

lemma tied (g h : Graph) (H : SumOK g h) (s : Sub) (e f : E)
    (he : inside s e = true) (hf : inside s f = true)
    (hs : c a s + c b s = 1)
    (h1 : c a (pairCoord e) + c b (pairCoord e) = 1)
    (h2 : c a (pairCoord f) + c b (pairCoord f) = 1) : g e = g f := by
  have hh := (link_to_clique g h H s e he hs h1).trans
    (link_to_clique g h H s f hf hs h2).symm
  cases ge : g e <;> cases gf : g f <;> simp_all [bit]

def label (e : E) : Option V :=
  ([some 0, none, some 0, some 0, some 1, some 1, some 2, some 0, some 0, some 0, some 3, some 4, none, some 5, some 0, none, some 5, some 6, some 0, none, some 5, none, some 7, none, some 7, some 1, some 7, none] : List (Option V)).getD e.val none
def rep (i : V) : E := ([0,4,6,10,11,13,17,22] : List E).getD i.val 0

lemma all_ties (g h : Graph) (H : SumOK g h) (e : E) (i : V)
    (hi : label e = some i) : g e = g (rep i) := by
  have h2 : g (2:E) = g (0:E) := tied g h H 27 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : g (3:E) = g (0:E) := tied g h H 27 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 : g (8:E) = g (0:E) := tied g h H 27 8 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9 : g (9:E) = g (0:E) := tied g h H 27 9 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h18 : g (18:E) = g (0:E) := tied g h H 27 18 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 : g (7:E) = g (0:E) := (tied g h H 22 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9
  have h14 : g (14:E) = g (0:E) := (tied g h H 22 14 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9
  have h5 : g (5:E) = g (4:E) := tied g h H 97 5 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h25 : g (25:E) = g (4:E) := tied g h H 97 25 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h16 : g (16:E) = g (13:E) := tied g h H 76 16 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h20 : g (20:E) = g (13:E) := tied g h H 76 20 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 : g (24:E) = g (22:E) := tied g h H 176 24 22 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 : g (26:E) = g (22:E) := tied g h H 176 26 22 (by decide) (by decide) (by decide) (by decide) (by decide)
  fin_cases e
  · change some (0:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    rfl
  · change none = some i at hi; contradiction
  · change some (0:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    exact h2
  · change some (0:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    exact h3
  · change some (1:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    rfl
  · change some (1:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    exact h5
  · change some (2:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    rfl
  · change some (0:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    exact h7
  · change some (0:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    exact h8
  · change some (0:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    exact h9
  · change some (3:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    rfl
  · change some (4:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    rfl
  · change none = some i at hi; contradiction
  · change some (5:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    rfl
  · change some (0:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    exact h14
  · change none = some i at hi; contradiction
  · change some (5:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    exact h16
  · change some (6:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    rfl
  · change some (0:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    exact h18
  · change none = some i at hi; contradiction
  · change some (5:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    exact h20
  · change none = some i at hi; contradiction
  · change some (7:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    rfl
  · change none = some i at hi; contradiction
  · change some (7:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    exact h24
  · change some (1:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    exact h25
  · change some (7:V) = some i at hi
    have he := Option.some.inj hi
    subst i
    exact h26
  · change none = some i at hi; contradiction

def encode (u0 u1 u2 u3 u4 u5 u6 u7 : Bool) : Sub :=
  ⟨(bit u0 + 2*bit u1 + 4*bit u2 + 8*bit u3 + 16*bit u4 +
      32*bit u5 + 64*bit u6 + 128*bit u7)%256,
    Nat.mod_lt _ (by decide)⟩
lemma encode_spec : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) (i : V),
    mem (encode a0 a1 a2 a3 a4 a5 a6 a7) i =
      ([a0,a1,a2,a3,a4,a5,a6,a7] : List Bool).getD i.val false := by decide

def encodeFun (u : V → Bool) : Sub :=
  encode (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7)
lemma encodeFun_spec (u : V → Bool) (i : V) : mem (encodeFun u) i = u i := by
  unfold encodeFun
  rw [encode_spec]
  fin_cases i <;> rfl

-- mask bit is the new edge state of each component, not the endpoint-relative flip.
def expand (m : Sub) (flipState : Bool) : Graph := fun e =>
  match label e with
  | none => false
  | some i => Bool.xor flipState (mem m i)

lemma pair_endpoints : ∀ e : E,
    c a (pairCoord e) + c b (pairCoord e) = (if (label e).isSome then 1 else 0) := by decide

lemma relabel (g h : Graph) (H : SumOK g h) :
    g = expand (encodeFun (fun i => g (rep i))) false ∧
    h = expand (encodeFun (fun i => g (rep i))) true := by
  have both (e : E) : bit (g e) + bit (h e) = (if (label e).isSome then 1 else 0) := by
    have hb := H (pairCoord e)
    rw [pair_endpoints, c_pair, c_pair] at hb
    exact hb
  constructor
  · funext e
    unfold expand
    cases he : label e with
    | none =>
      have h2 := both e
      rewrite [he] at h2
      cases ge : g e <;> cases hx : h e <;> simp_all [bit]
    | some i =>
      change g e = (false ^^ mem (encodeFun (fun i => g (rep i))) i)
      rw [Bool.false_xor, encodeFun_spec]
      exact all_ties g h H e i he
  · funext e
    unfold expand
    cases he : label e with
    | none =>
      have h2 := both e
      rewrite [he] at h2
      cases ge : g e <;> cases hx : h e <;> simp_all [bit]
    | some i =>
      change h e = (true ^^ mem (encodeFun (fun i => g (rep i))) i)
      rw [Bool.true_xor, encodeFun_spec, ← all_ties g h H e i he]
      have h2 := both e
      rewrite [he] at h2
      cases ge : g e <;> cases hx : h e <;> simp_all [bit]

def aState : Sub := encodeFun (fun i => a (rep i))
def bState : Sub := encodeFun (fun i => b (rep i))
lemma expand_ends : ∀ e : E,
    expand aState false e = a e ∧ expand aState true e = b e ∧
    expand bState false e = b e ∧ expand bState true e = a e := by decide

def obs (i : Fin 11) : List E × List E :=
  ([([7,8,13], []),
    ([0,4,10], []),
    ([0,5,11], []),
    ([3,4,22], []),
    ([3,6,24], []),
    ([14,17,24], []),
    ([4,6,26], []),
    ([0,7,17,6], [1,12]),
    ([5,16,17,6], [1,27]),
    ([16,25,26,17], [15,27]),
    ([10,26,17,16,11], [12,7,15,25,27])] : List (List E × List E)).getD i.val ([], [])

def HasObs (g : Graph) (i : Fin 11) : Prop :=
  ((obs i).1.all g = true) ∧ ((obs i).2.all (fun e => !g e) = true)
instance (g : Graph) (i : Fin 11) : Decidable (HasObs g i) := by
  unfold HasObs
  infer_instance

lemma has_present {g : Graph} {i : Fin 11} (H : HasObs g i) (e : E)
    (h : e ∈ (obs i).1) : g e = true := (List.all_eq_true.mp H.1) e h
lemma has_absent {g : Graph} {i : Fin 11} (H : HasObs g i) (e : E)
    (h : e ∈ (obs i).2) : g e = false := by
  have q := (List.all_eq_true.mp H.2) e h
  cases gg : g e <;> simp_all

lemma clique_obstruction {g h : Graph} (H : SumOK g h) (i : Fin 11) (s : Sub)
    (hs : c a s + c b s = 0)
    (he : ∃ e, inside s e = true)
    (hall : ∀ e, inside s e = true → e ∈ (obs i).1)
    (ho : HasObs g i) : False := by
  have hp : cliq g s := fun e he' => has_present ho e (hall e he')
  have hc : c g s = 1 := by simp [c,he,hp]
  have heq := H s
  rw [hs,hc] at heq
  omega

lemma obs_sound {g h : Graph} (Hg : Chordal g) (H : SumOK g h)
    (i : Fin 11) (hi : HasObs g i) : False := by
  fin_cases i
  · exact clique_obstruction H 0 14 (by decide) (by decide) (by decide) hi
  · exact clique_obstruction H 1 35 (by decide) (by decide) (by decide) hi
  · exact clique_obstruction H 2 67 (by decide) (by decide) (by decide) hi
  · exact clique_obstruction H 3 49 (by decide) (by decide) (by decide) hi
  · exact clique_obstruction H 4 145 (by decide) (by decide) (by decide) hi
  · exact clique_obstruction H 5 148 (by decide) (by decide) (by decide) hi
  · exact clique_obstruction H 6 161 (by decide) (by decide) (by decide) hi
  · obtain ⟨u, hu, hs⟩ := Hg ({0, 1, 2, 7} : Finset V) (by decide)
    fin_cases u
    · have hp : adj g 0 7 = true := has_present hi 6 (by decide)
      have hq : adj g 0 1 = true := has_present hi 0 (by decide)
      have hno : adj g 7 1 = false := has_absent hi 12 (by decide)
      have hyes := hs 7 (by decide) 1 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
    · have hp : adj g 1 0 = true := has_present hi 0 (by decide)
      have hq : adj g 1 2 = true := has_present hi 7 (by decide)
      have hno : adj g 0 2 = false := has_absent hi 1 (by decide)
      have hyes := hs 0 (by decide) 2 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
    · have hp : adj g 2 1 = true := has_present hi 7 (by decide)
      have hq : adj g 2 7 = true := has_present hi 17 (by decide)
      have hno : adj g 1 7 = false := has_absent hi 12 (by decide)
      have hyes := hs 1 (by decide) 7 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
    · exact (by decide : ¬ (3 : V) ∈ ({0, 1, 2, 7} : Finset V)) hu
    · exact (by decide : ¬ (4 : V) ∈ ({0, 1, 2, 7} : Finset V)) hu
    · exact (by decide : ¬ (5 : V) ∈ ({0, 1, 2, 7} : Finset V)) hu
    · exact (by decide : ¬ (6 : V) ∈ ({0, 1, 2, 7} : Finset V)) hu
    · have hp : adj g 7 2 = true := has_present hi 17 (by decide)
      have hq : adj g 7 0 = true := has_present hi 6 (by decide)
      have hno : adj g 2 0 = false := has_absent hi 1 (by decide)
      have hyes := hs 2 (by decide) 0 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
  · obtain ⟨u, hu, hs⟩ := Hg ({0, 6, 2, 7} : Finset V) (by decide)
    fin_cases u
    · have hp : adj g 0 7 = true := has_present hi 6 (by decide)
      have hq : adj g 0 6 = true := has_present hi 5 (by decide)
      have hno : adj g 7 6 = false := has_absent hi 27 (by decide)
      have hyes := hs 7 (by decide) 6 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
    · exact (by decide : ¬ (1 : V) ∈ ({0, 6, 2, 7} : Finset V)) hu
    · have hp : adj g 2 6 = true := has_present hi 16 (by decide)
      have hq : adj g 2 7 = true := has_present hi 17 (by decide)
      have hno : adj g 6 7 = false := has_absent hi 27 (by decide)
      have hyes := hs 6 (by decide) 7 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
    · exact (by decide : ¬ (3 : V) ∈ ({0, 6, 2, 7} : Finset V)) hu
    · exact (by decide : ¬ (4 : V) ∈ ({0, 6, 2, 7} : Finset V)) hu
    · exact (by decide : ¬ (5 : V) ∈ ({0, 6, 2, 7} : Finset V)) hu
    · have hp : adj g 6 0 = true := has_present hi 5 (by decide)
      have hq : adj g 6 2 = true := has_present hi 16 (by decide)
      have hno : adj g 0 2 = false := has_absent hi 1 (by decide)
      have hyes := hs 0 (by decide) 2 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
    · have hp : adj g 7 2 = true := has_present hi 17 (by decide)
      have hq : adj g 7 0 = true := has_present hi 6 (by decide)
      have hno : adj g 2 0 = false := has_absent hi 1 (by decide)
      have hyes := hs 2 (by decide) 0 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
  · obtain ⟨u, hu, hs⟩ := Hg ({2, 6, 5, 7} : Finset V) (by decide)
    fin_cases u
    · exact (by decide : ¬ (0 : V) ∈ ({2, 6, 5, 7} : Finset V)) hu
    · exact (by decide : ¬ (1 : V) ∈ ({2, 6, 5, 7} : Finset V)) hu
    · have hp : adj g 2 7 = true := has_present hi 17 (by decide)
      have hq : adj g 2 6 = true := has_present hi 16 (by decide)
      have hno : adj g 7 6 = false := has_absent hi 27 (by decide)
      have hyes := hs 7 (by decide) 6 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
    · exact (by decide : ¬ (3 : V) ∈ ({2, 6, 5, 7} : Finset V)) hu
    · exact (by decide : ¬ (4 : V) ∈ ({2, 6, 5, 7} : Finset V)) hu
    · have hp : adj g 5 6 = true := has_present hi 25 (by decide)
      have hq : adj g 5 7 = true := has_present hi 26 (by decide)
      have hno : adj g 6 7 = false := has_absent hi 27 (by decide)
      have hyes := hs 6 (by decide) 7 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
    · have hp : adj g 6 2 = true := has_present hi 16 (by decide)
      have hq : adj g 6 5 = true := has_present hi 25 (by decide)
      have hno : adj g 2 5 = false := has_absent hi 15 (by decide)
      have hyes := hs 2 (by decide) 5 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
    · have hp : adj g 7 5 = true := has_present hi 26 (by decide)
      have hq : adj g 7 2 = true := has_present hi 17 (by decide)
      have hno : adj g 5 2 = false := has_absent hi 15 (by decide)
      have hyes := hs 5 (by decide) 2 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
  · obtain ⟨u, hu, hs⟩ := Hg ({1, 5, 7, 2, 6} : Finset V) (by decide)
    fin_cases u
    · exact (by decide : ¬ (0 : V) ∈ ({1, 5, 7, 2, 6} : Finset V)) hu
    · have hp : adj g 1 6 = true := has_present hi 11 (by decide)
      have hq : adj g 1 5 = true := has_present hi 10 (by decide)
      have hno : adj g 6 5 = false := has_absent hi 25 (by decide)
      have hyes := hs 6 (by decide) 5 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
    · have hp : adj g 2 7 = true := has_present hi 17 (by decide)
      have hq : adj g 2 6 = true := has_present hi 16 (by decide)
      have hno : adj g 7 6 = false := has_absent hi 27 (by decide)
      have hyes := hs 7 (by decide) 6 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
    · exact (by decide : ¬ (3 : V) ∈ ({1, 5, 7, 2, 6} : Finset V)) hu
    · exact (by decide : ¬ (4 : V) ∈ ({1, 5, 7, 2, 6} : Finset V)) hu
    · have hp : adj g 5 1 = true := has_present hi 10 (by decide)
      have hq : adj g 5 7 = true := has_present hi 26 (by decide)
      have hno : adj g 1 7 = false := has_absent hi 12 (by decide)
      have hyes := hs 1 (by decide) 7 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
    · have hp : adj g 6 2 = true := has_present hi 16 (by decide)
      have hq : adj g 6 1 = true := has_present hi 11 (by decide)
      have hno : adj g 2 1 = false := has_absent hi 7 (by decide)
      have hyes := hs 2 (by decide) 1 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction
    · have hp : adj g 7 5 = true := has_present hi 26 (by decide)
      have hq : adj g 7 2 = true := has_present hi 17 (by decide)
      have hno : adj g 5 2 = false := has_absent hi 15 (by decide)
      have hyes := hs 5 (by decide) 2 (by decide) (by decide) hp hq
      rw [hno] at hyes
      contradiction

lemma cover : ∀ m : Sub, m = aState ∨ m = bState ∨
    (∃ i : Fin 11, HasObs (expand m false) i) ∨
    (∃ i : Fin 11, HasObs (expand m true) i) := by decide

theorem no_rhombus (g h : Graph) (Hg : Chordal g) (Hh : Chordal h) (H : SumOK g h) :
    (g = a ∧ h = b) ∨ (g = b ∧ h = a) := by
  let m := encodeFun (fun i => g (rep i))
  obtain ⟨h1,h2⟩ := relabel g h H
  change g = expand m false at h1
  change h = expand m true at h2
  rcases cover m with ea | eb | ⟨i, hi⟩ | ⟨i, hi⟩
  · left
    exact ⟨h1.trans (ea ▸ funext (fun e => (expand_ends e).1)),
      h2.trans (ea ▸ funext (fun e => (expand_ends e).2.1))⟩
  · right
    exact ⟨h1.trans (eb ▸ funext (fun e => (expand_ends e).2.2.1)),
      h2.trans (eb ▸ funext (fun e => (expand_ends e).2.2.2))⟩
  · exact False.elim (obs_sound Hg H i (h1 ▸ hi))
  · have H' : SumOK h g := fun s => (Nat.add_comm _ _).trans (H s)
    exact False.elim (obs_sound Hh H' i (h2 ▸ hi))

#print axioms sum_identity
#print axioms no_rhombus

noncomputable def point (g : Graph) : Sub → ℝ := fun s => c g s
noncomputable def polytope : Set (Sub → ℝ) :=
  convexHull ℝ {p | ∃ g : Graph, Chordal g ∧ p = point g}

lemma point_mem (g : Graph) (Hg : Chordal g) : point g ∈ polytope :=
  subset_convexHull ℝ _ ⟨g,Hg,rfl⟩

lemma point_01 (g : Graph) (s : Sub) : point g s = 0 ∨ point g s = 1 := by
  rcases c_range g s with h|h <;> simp [point,h]

lemma point_vertex (g : Graph) (Hg : Chordal g) :
    point g ∈ polytope.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.2 ⟨point_mem g Hg, ?_⟩
  intro x hx y hy hxy
  obtain ⟨u,v,hu,hv,huv,heq⟩ := hxy
  have bounds (s : Sub) : polytope ⊆ {p | 0 ≤ p s ∧ p s ≤ 1} := by
    apply convexHull_min
    · rintro _ ⟨j,_,rfl⟩
      rcases point_01 j s with hh|hh <;> simp [hh]
    · intro f hf h hh α β hα hβ hsum
      change 0 ≤ α * f s + β * h s ∧ α * f s + β * h s ≤ 1
      change 0 ≤ f s ∧ f s ≤ 1 at hf
      change 0 ≤ h s ∧ h s ≤ 1 at hh
      constructor
      · exact add_nonneg (mul_nonneg hα hf.1) (mul_nonneg hβ hh.1)
      · calc
        _ ≤ α*1 + β*1 := add_le_add (mul_le_mul_of_nonneg_left hf.2 hα)
          (mul_le_mul_of_nonneg_left hh.2 hβ)
        _ = 1 := by simpa using hsum
  funext s
  have X : 0 ≤ x s ∧ x s ≤ 1 := bounds s hx
  have Y : 0 ≤ y s ∧ y s ≤ 1 := bounds s hy
  have hh := congrFun heq s
  change u*x s + v*y s = point g s at hh
  rcases point_01 g s with hz|ho
  · rw [hz] at hh ⊢
    by_contra H
    have ht : 0 < x s := lt_of_le_of_ne X.1 (Ne.symm H)
    linarith [mul_pos hu ht, mul_nonneg hv.le Y.1]
  · rw [ho] at hh ⊢
    by_contra H
    have ht : x s < 1 := lt_of_le_of_ne X.2 H
    have ux := mul_lt_mul_of_pos_left ht hu
    have vy := mul_le_mul_of_nonneg_left Y.2 hv.le
    linarith

lemma pair_a0 : c a (pairCoord 0) = 1 := by decide
lemma pair_b0 : c b (pairCoord 0) = 0 := by decide
lemma pair_a4 : c a (pairCoord 4) = 1 := by decide
lemma pair_b4 : c b (pairCoord 4) = 0 := by decide
lemma pair_z0 : c z (pairCoord 0) = 1 := by decide
lemma pair_z4 : c z (pairCoord 4) = 0 := by decide

lemma endpoints_distinct : point a ≠ point b := by
  intro H
  have h := congrFun H (pairCoord 0)
  norm_num [point, pair_a0, pair_b0] at h

lemma z_off : point z ∉ segment ℝ (point a) (point b) := by
  rintro ⟨u,v,_,_,_,h⟩
  have h0 := congrFun h (pairCoord 0)
  have h4 := congrFun h (pairCoord 4)
  norm_num [point, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pair_a0, pair_b0, pair_a4, pair_b4, pair_z0, pair_z4] at h0 h4
  linarith

theorem no_edge : ¬ IsExtreme ℝ polytope (segment ℝ (point a) (point b)) := by
  intro hE
  let p : Sub → ℝ := (1/3 : ℝ) • point a + (2/3 : ℝ) • point b
  let q : Sub → ℝ := (1/2 : ℝ) • point w + (1/2 : ℝ) • point t
  have hp : p ∈ segment ℝ (point a) (point b) :=
    ⟨1/3,2/3,by norm_num,by norm_num,by norm_num,rfl⟩
  have hq : q ∈ polytope := (convex_convexHull ℝ _)
    (point_mem w w_chordal) (point_mem t t_chordal)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hpq : p ∈ openSegment ℝ (point z) q := by
    refine ⟨1/3,2/3,by norm_num,by norm_num,by norm_num,?_⟩
    funext s
    have H : (c z s : ℝ) + (c w s : ℝ) + (c t s : ℝ) = (c a s : ℝ) + 2*(c b s : ℝ) := by
      exact_mod_cast sum_identity s
    simp [p,q,point,Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  exact z_off (hE.left_mem_of_mem_openSegment (point_mem z z_chordal) hq hp hpq)

/-- A counterexample to the Linusson–Restadh chordal graph polytope
rhombus conjecture on eight labeled vertices. -/
theorem counterexample :
    point a ∈ polytope.extremePoints ℝ ∧ point b ∈ polytope.extremePoints ℝ ∧
    point a ≠ point b ∧ ¬ IsExtreme ℝ polytope (segment ℝ (point a) (point b)) ∧
    ∀ g h : Graph, Chordal g → Chordal h →
      point g + point h = point a + point b →
      (g = a ∧ h = b) ∨ (g = b ∧ h = a) := by
  refine ⟨point_vertex a a_chordal, point_vertex b b_chordal, endpoints_distinct, no_edge, ?_⟩
  intro g h hg hh H
  apply no_rhombus g h hg hh
  intro s
  have hz := congrFun H s
  change (c g s : ℝ) + (c h s : ℝ) = (c a s : ℝ) + (c b s : ℝ) at hz
  exact_mod_cast hz

#print axioms no_edge
#print axioms counterexample

lemma subset_encoding_inverse : ∀ s : Sub, encodeFun (mem s) = s := by decide

/-- Direct formulation in terms of arbitrary vertices of the convex hull,
not only in terms of generating graph encodings. -/
theorem rhombus_conjecture_false :
    ∃ x y, x ∈ polytope.extremePoints ℝ ∧ y ∈ polytope.extremePoints ℝ ∧
      x ≠ y ∧ ¬ IsExtreme ℝ polytope (segment ℝ x y) ∧
      ∀ p q, p ∈ polytope.extremePoints ℝ → q ∈ polytope.extremePoints ℝ → p + q = x + y →
        (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
  refine ⟨point a, point b, point_vertex a a_chordal, point_vertex b b_chordal,
    endpoints_distinct, no_edge, ?_⟩
  intro p q hp hq He
  have hp' : p ∈ {v : Sub → ℝ | ∃ g : Graph, Chordal g ∧ v = point g} :=
    extremePoints_convexHull_subset (by simpa only [polytope] using hp)
  have hq' : q ∈ {v : Sub → ℝ | ∃ g : Graph, Chordal g ∧ v = point g} :=
    extremePoints_convexHull_subset (by simpa only [polytope] using hq)
  obtain ⟨gp,hgp,rfl⟩ := hp'
  obtain ⟨gq,hgq,rfl⟩ := hq'
  have ans := counterexample.2.2.2.2 gp gq hgp hgq He
  rcases ans with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

#print axioms subset_encoding_inverse
#print axioms rhombus_conjecture_false
end ChordalRhombus8
