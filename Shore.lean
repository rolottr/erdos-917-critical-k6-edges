import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A quarter bound from a large set with binary edge-deletion colorings.
We count ordered edges. Connectivity is expressed by the absence of a Boolean cut.
-/

open SimpleGraph Finset
namespace Shore

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edges (A B : Finset V) : ℕ := ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0

def Conn (A : Finset V) : Prop :=
  ∀ f : V → Bool, (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → f x = f y) →
    ∀ x ∈ A, ∀ y ∈ A, f x = f y

def Bi (A : Finset V) (b : V → Bool) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → b x ≠ b y

noncomputable def tips (A : Finset V) : Finset V := by
  classical
  exact A.filter fun x => Conn G (A.erase x)

omit [DecidableRel G.Adj] in
lemma mem_tips {x : V} {A : Finset V} :
    x ∈ tips G A ↔ x ∈ A ∧ Conn G (A.erase x) := by
  classical
  simp [tips]

omit [DecidableEq V] in
lemma flip (A B : Finset V) : edges G A B = edges G B A := by
  unfold edges
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [adj_comm (u := x) (v := y)]

lemma add_left {A B : Finset V} (d : Disjoint A B) (X : Finset V) :
    edges G (A ∪ B) X = edges G A X + edges G B X :=
  sum_union d

lemma add_right {A B : Finset V} (d : Disjoint A B) (X : Finset V) :
    edges G X (A ∪ B) = edges G X A + edges G X B := by
  rw [flip, add_left G d, flip G A, flip G B]

lemma split {A B : Finset V} (d : Disjoint A B)
    (h : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    edges G (A ∪ B) (A ∪ B) = edges G A A + edges G B B := by
  have z : edges G A B = 0 := sum_eq_zero fun x hx =>
    sum_eq_zero fun y hy => ite_eq_right (h x hx y hy)
  rw [add_left G d, add_right G d, add_right G d, flip G B A, z]
  omega

omit [DecidableRel G.Adj] in
lemma sep {R : Finset V} (h : ¬ Conn G R) :
    ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ R = A ∪ B ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
  unfold Conn at h
  push Not at h
  obtain ⟨f, hf, x, hx, y, hy, hxy⟩ := h
  refine ⟨R.filter (fun z => f z = f x), R.filter (fun z => f z ≠ f x),
    ⟨x, by simp [hx]⟩, ⟨y, by simp [hy, Ne.symm hxy]⟩,
    disjoint_left.mpr ?_, ?_, ?_⟩
  · simp only [mem_filter]
    grind
  · ext t
    simp only [mem_union, mem_filter]
    grind
  · simp only [mem_filter]
    grind

lemma balance {A : Finset V} {b : V → Bool} (hb : Bi G A b) :
    2 * edges G A A ≤ A.card ^ 2 := by
  let P := A.filter fun x => b x = true
  let Q := A.filter fun x => b x ≠ true
  have card : P.card + Q.card = A.card := card_filter_add_card_filter_not _
  have un : P ∪ Q = A := by ext; simp [P, Q]; grind
  have dj : Disjoint P Q := by simp [Finset.disjoint_left, P, Q]; grind
  have bound (X Y : Finset V) (sub : X ⊆ A)
      (hs : ∀ x ∈ X, ∀ y ∈ A, b x ≠ b y → y ∈ Y) :
      edges G X A ≤ X.card * Y.card := by
    refine (sum_le_card_nsmul X _ Y.card ?_).trans (by simp)
    intro x hx
    rw [sum_boole, Nat.cast_id]
    exact card_le_card fun y hy => by
      obtain ⟨ha, he⟩ := mem_filter.mp hy
      exact hs x hx y ha (hb x (sub hx) y ha he)
  have p := bound P Q (filter_subset _ _) (by simp [P,Q]; grind)
  have q := bound Q P (filter_subset _ _) (by simp [P,Q]; grind)
  have eq := add_left G dj A
  rw [un] at eq
  rw [eq, ← card]
  nlinarith [sq_nonneg ((P.card : ℤ) - Q.card)]


omit [DecidableRel G.Adj] in
lemma cut_side {A B R : Finset V} {z : V}
    (un : R = insert z (A ∪ B)) (h : Conn G R)
    (sepAB : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    Conn G (insert z A) := by
  subst R
  intro f hf x hx y hy
  let g := fun t => if t ∈ insert z A then f t else f z
  have const : ∀ u ∈ insert z (A ∪ B), ∀ v ∈ insert z (A ∪ B),
      G.Adj u v → g u = g v := by
    intro u hu v hv e
    have e' := e.symm
    simp only [mem_insert, mem_union, g] at *
    split_ifs <;> grind
  have eq := h g const x (by grind) y (by grind)
  simpa only [g, ite_eq_left hx, ite_eq_left hy] using eq

omit [DecidableRel G.Adj] in
lemma cut_tips {A B R : Finset V} {z : V}
    (un : R = insert z (A ∪ B)) (dj : Disjoint A B)
    (hB : Conn G (insert z B)) :
    (tips G (insert z A)).erase z ⊆ tips G R := by
  subst R
  intro x hx
  obtain ⟨xz, xt⟩ := mem_erase.mp hx
  obtain ⟨xa, ha⟩ := (mem_tips G).mp xt
  have xb : x ∉ B := fun h => disjoint_left.mp dj (by grind : x ∈ A) h
  refine (mem_tips G).mpr ⟨by grind, ?_⟩
  intro f hf u hu v hv
  have aux (t : V) (ht : t ∈ (insert z (A ∪ B)).erase x) : f t = f z := by
    by_cases ta : t ∈ A
    · exact ha f (fun p hp q hq => hf p (by grind) q (by grind)) t (by grind) z (by grind)
    · exact hB f (fun p hp q hq => hf p (by grind) q (by grind)) t (by grind) z (by grind)
  exact (aux u hu).trans (aux v hv).symm

lemma cut_edges {A B : Finset V} {z : V} (az : z ∉ A) (bz : z ∉ B)
    (dj : Disjoint A B) (sepAB : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    edges G (insert z (A ∪ B)) (insert z (A ∪ B)) =
      edges G (insert z A) (insert z A) + edges G (insert z B) (insert z B) := by
  have aux (X : Finset V) (hz : z ∉ X) :
      edges G (insert z X) (insert z X) =
        edges G X X + 2 * edges G {z} X := by
    have d : Disjoint {z} X := by simpa
    rw [← singleton_union, add_left G d, add_right G d, add_right G d, flip G X {z}]
    have zz : edges G {z} {z} = 0 := by simp [edges]
    omega
  rw [aux _ (by simp [az, bz]), aux A az, aux B bz, split G dj sepAB, add_right G dj]
  omega


lemma tip_estimate {b : V → Bool} (R : Finset V) (size : 2 ≤ R.card)
    (cn : Conn G R) (bi : Bi G R b) :
    2 ≤ (tips G R).card ∧
    2 * edges G R R + 4 * (tips G R).card ≤ (tips G R).card ^ 2 + 4 * R.card := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases all : ∀ x ∈ R, Conn G (R.erase x)
    · have eq : tips G R = R := by ext; simp [mem_tips]; grind
      rw [eq]
      exact ⟨size, Nat.add_le_add_right (balance G bi) _⟩
    push Not at all
    obtain ⟨z, hz, bad⟩ := all
    obtain ⟨A,B,ha,hb,dj,eq,hab⟩ := sep G bad
    have un : R = insert z (A ∪ B) := by rw [← eq, insert_erase hz]
    have az : z ∉ A := fun h => notMem_erase z R (eq.symm ▸ mem_union_left B h)
    have bz : z ∉ B := fun h => notMem_erase z R (eq.symm ▸ mem_union_right A h)
    have an := card_pos.mpr ha
    have bn := card_pos.mpr hb
    have a1 := card_insert_of_notMem az
    have b1 := card_insert_of_notMem bz
    have total := card_erase_add_one hz
    rw [eq,card_union_of_disjoint dj] at total
    have ca := cut_side G un cn hab
    have un' : R = insert z (B ∪ A) := by rw [union_comm]; exact un
    have cb := cut_side G un' cn (fun x hx y hy e => hab y hy x hx e.symm)
    have sa : insert z A ⊆ R := by grind
    have sb : insert z B ⊆ R := by grind
    obtain ⟨ka, ea⟩ := ih (insert z A) ⟨sa,fun h => by have := card_le_card h; omega⟩ (by omega) ca
        (fun x hx y hy => bi x (sa hx) y (sa hy))
    obtain ⟨kb, eb⟩ := ih (insert z B) ⟨sb,fun h => by have := card_le_card h; omega⟩ (by omega) cb
        (fun x hx y hy => bi x (sb hx) y (sb hy))
    have low : (tips G (insert z A)).card + (tips G (insert z B)).card ≤
        (tips G R).card + 2 := by
      have dis : Disjoint ((tips G (insert z A)).erase z) ((tips G (insert z B)).erase z) := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        simp only [mem_erase, mem_tips, mem_insert] at hx hy
        exact Finset.disjoint_left.mp dj (hx.2.1.resolve_left hx.1) (hy.2.1.resolve_left hy.1)
      have hh := card_le_card (union_subset (cut_tips G un dj cb) (cut_tips G un' dj.symm ca))
      rw [card_union_of_disjoint dis] at hh
      have aux (T : Finset V) : T.card ≤ (T.erase z).card + 1 := by
        by_cases h : z ∈ T
        · exact (card_erase_add_one h).symm.le
        · rw [erase_eq_of_notMem h]; omega
      have := aux (tips G (insert z A))
      have := aux (tips G (insert z B))
      omega
    have arc := cut_edges G az bz dj hab
    rw [← un] at arc
    refine ⟨by omega, ?_⟩
    have combine (a b k : ℕ) (u : 2 ≤ a) (v : 2 ≤ b) (w : a + b ≤ k+2) :
        a^2 + b^2 + 4*k + 4 ≤ k^2 + 4*a + 4*b := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le u
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le v
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show 2 + i + j ≤ k by omega)
      nlinarith
    have := combine _ _ _ ka kb low
    omega


/-- Two remaining colors for every marked deletion, with a neighbor of each
color at the marked vertex. Only the colors in R need to be recorded. -/
def Binary (R S : Finset V) : Prop :=
  ∀ x ∈ R, ∃ c : V → Bool, Bi G (R.erase x) c ∧
    ∀ t : Bool, ∃ w, G.Adj x w ∧ (w ∈ S ∨ w ∈ R.erase x ∧ c w = t) ∧
       ∀ y ∈ R.erase x, c y = t → ¬ G.Adj y w

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma align {T : Finset V} (cn : Conn G T) {b c : V → Bool}
    (bi : Bi G T b) (ci : Bi G T c) (a : Bool) :
    ∃ t, ∀ x ∈ T, (c x = t ↔ b x = a) := by
  by_cases hn : T.Nonempty
  · obtain ⟨z,hz⟩ := hn
    let f := fun u => decide (c u = b u)
    have hf : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → f x = f y := by
      intro x hx y hy he
      have h := bi x hx y hy he
      have i := ci x hx y hy he
      unfold f
      cases bx : b x <;> cases by' : b y <;> cases cx : c x <;> cases cy : c y <;> grind
    refine ⟨if f z then a else !a, ?_⟩
    intro x hx
    rw [cn f hf z hz x hx]
    unfold f
    cases b x <;> cases c x <;> cases a <;> decide
  · exact ⟨false, fun x hx => False.elim (hn ⟨x,hx⟩)⟩

omit [DecidableRel G.Adj] in
lemma outside {R S : Finset V} {b : V → Bool} (bi : Bi G R b) (bin : Binary G R S)
    {x : V} (hx : x ∈ tips G R) :
    ∃ w ∈ S, G.Adj x w ∧ ∀ y ∈ R, b y = b x → G.Adj y w → y = x := by
  obtain ⟨xr,cn⟩ := (mem_tips G).mp hx
  obtain ⟨c,ci,hw⟩ := bin x xr
  obtain ⟨t,ht⟩ := align G cn (b:=b)
    (fun p hp q hq => bi p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)) ci (b x)
  obtain ⟨w,e,hw',hy⟩ := hw t
  refine ⟨w, hw'.resolve_right ?_, e, ?_⟩
  · rintro ⟨h,f⟩
    exact bi x xr w (mem_of_mem_erase h) e ((ht w h).mp f).symm
  · intro y yr yb ey
    by_contra yn
    have m := mem_erase.mpr ⟨yn,yr⟩
    exact hy y m ((ht y m).mpr yb) ey

def holes (S : Finset V) (x : V) := (S.filter fun w => ¬ G.Adj x w).card

lemma charge {R S X : Finset V} {b : V → Bool} (bi : Bi G R b) (bin : Binary G R S)
    (sub : X ⊆ tips G R) (same : ∀ u ∈ X, ∀ v ∈ X, b u = b v) :
    X.card ^ 2 ≤ ∑ y ∈ X, (holes G S y + 1) := by
  have aux (y : V) (hy : y ∈ X) : X.card ≤ holes G S y + 1 := by
    have wit (x : V) (hx : x ∈ X.erase y) := outside G bi bin (sub (mem_of_mem_erase hx))
    choose w hw he hu using wit
    let f x := if h : x ∈ X.erase y then w x h else y
    have le : (X.erase y).card ≤ holes G S y := by
      apply card_le_card_of_injOn f
      · intro x hx
        change x ∈ X.erase y at hx
        rw [show f x = w x hx by simp only [f,dite_eq_left hx]]
        exact mem_filter.mpr ⟨hw x hx, fun a => (mem_erase.mp hx).1
          (hu x hx y ((mem_tips G).mp (sub hy)).1 (same y hy x (mem_of_mem_erase hx)) a).symm⟩
      · intro x hx z hz eq
        change x ∈ X.erase y at hx
        change z ∈ X.erase y at hz
        simp only [f,dite_eq_left hx,dite_eq_left hz] at eq
        exact hu z hz x ((mem_tips G).mp (sub (mem_of_mem_erase hx))).1
          (same x (mem_of_mem_erase hx) z (mem_of_mem_erase hz)) (eq ▸ he x hx)
    exact (card_erase_add_one hy).symm.le.trans (Nat.add_le_add_right le 1)
  simpa [sq] using sum_le_sum aux

lemma charge_all {R S : Finset V} {b : V → Bool} (bi : Bi G R b) (bin : Binary G R S) :
    (tips G R).card ^ 2 ≤ 2 * ((∑ y ∈ R, holes G S y) + (tips G R).card) := by
  let T := tips G R
  let P := T.filter fun x => b x = true
  let Q := T.filter fun x => b x ≠ true
  have card : P.card + Q.card = T.card := card_filter_add_card_filter_not _
  have un : P ∪ Q = T := by ext; simp [P, Q]; grind
  have dj : Disjoint P Q := by simp [Finset.disjoint_left, P, Q]; grind
  have p := charge G bi bin (show P ⊆ T from filter_subset _ _) (by simp [P]; grind)
  have q := charge G bi bin (show Q ⊆ T from filter_subset _ _) (by simp [Q]; grind)
  have cost := Nat.add_le_add p q
  rw [← sum_union dj, un] at cost
  have sub : T ⊆ R := fun _ h => ((mem_tips G).mp h).1
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at cost
  have total := cost.trans (Nat.add_le_add_right (sum_le_sum_of_subset sub) T.card)
  change T.card ^ 2 ≤ 2 * ((∑ y ∈ R, holes G S y) + T.card)
  rw [← card]
  nlinarith [sq_nonneg ((P.card : ℤ) - Q.card)]


omit [DecidableRel G.Adj] in
lemma restrict {A R S : Finset V} (bin : Binary G R S) (sub : A ⊆ R)
    (closed : ∀ x ∈ A, ∀ w ∈ R, G.Adj x w → w ∈ A) : Binary G A S := by
  intro x hx
  obtain ⟨c, hc, hw⟩ := bin x (sub hx)
  have incl := erase_subset_erase x sub
  refine ⟨c, fun p hp q hq => hc p (incl hp) q (incl hq), fun t => ?_⟩
  obtain ⟨w, e, m, f⟩ := hw t
  refine ⟨w, e, m.imp_right ?_, fun y hy => f y (incl hy)⟩
  rintro ⟨wr, h⟩
  exact ⟨mem_erase.mpr ⟨(mem_erase.mp wr).1, closed x hx w (mem_of_mem_erase wr) e⟩, h⟩

theorem internal {R S : Finset V} {b : V → Bool} (bi : Bi G R b) (bin : Binary G R S) :
    edges G R R ≤ (∑ x ∈ R, holes G S x) + 2 * R.card := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases small : R.card < 2
    · have h := balance G bi
      rcases (show R.card = 0 ∨ R.card = 1 by omega) with hh|hh <;> rw [hh] at h <;> omega
    by_cases cn : Conn G R
    · obtain ⟨_, e⟩ := tip_estimate G R (by omega) cn bi
      have h := charge_all G bi bin
      omega
    obtain ⟨A, B, ha, hb, dj, un, se⟩ := sep G cn
    have size := card_union_of_disjoint dj
    rw [← un] at size
    have := card_pos.mpr ha
    have := card_pos.mpr hb
    have sa : A ⊆ R := un ▸ subset_union_left
    have sb : B ⊆ R := un ▸ subset_union_right
    have ba := restrict G bin sa (by
      intro x hx w hw e
      rw [un,mem_union] at hw
      exact hw.resolve_right (fun m => se x hx w m e))
    have bb := restrict G bin sb (by
      intro x hx w hw e
      rw [un,mem_union] at hw
      exact hw.resolve_left (fun m => se w m x hx e.symm))
    have a := ih A ⟨sa,fun h => by have := card_le_card h; omega⟩
      (fun x hx y hy => bi x (sa hx) y (sa hy)) ba
    have b' := ih B ⟨sb,fun h => by have := card_le_card h; omega⟩
      (fun x hx y hy => bi x (sb hx) y (sb hy)) bb
    rw [un, split G dj se, sum_union dj, card_union_of_disjoint dj]
    omega

omit [DecidableEq V] in
lemma cross {R S : Finset V} : edges G R S + (∑ x ∈ R, holes G S x) = R.card * S.card := by
  unfold edges holes
  rw [← sum_add_distrib]
  calc
    _ = ∑ _x ∈ R, S.card := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_boole, Nat.cast_id]
      exact card_filter_add_card_filter_not _
    _ = _ := by simp

variable [Fintype V]

omit [DecidableEq V] in
lemma all_edges (A : Finset V) : edges G A univ = ∑ x ∈ A, G.degree x := by
  refine sum_congr rfl fun x _ => ?_
  rw [sum_boole, Nat.cast_id, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree]

theorem cut {R S : Finset V} {b : V → Bool} (bi : Bi G R b) (bin : Binary G R S)
    (dj : Disjoint R S) (un : R ∪ S = univ) {gap : ℕ} (h : G.maxDegree ≤ R.card + gap) :
    4 * G.edgeFinset.card ≤ (Fintype.card V)^2 + 2 * gap * Fintype.card V + 4 * Fintype.card V := by
  have est := internal G bi bin
  have cr := cross G (R:=R) (S:=S)
  have d : edges G S univ ≤ S.card * (R.card + gap) := by
    rw [all_edges]
    simpa using sum_le_card_nsmul S (fun x => G.degree x) (R.card + gap)
      (fun x _ => (degree_le_maxDegree G x).trans h)
  have h1 := add_left G dj univ
  rw [un, all_edges, sum_degrees_eq_twice_card_edges] at h1
  have h2 := add_right G dj R
  rw [un] at h2
  have h3 := card_union_of_disjoint dj
  rw [un,card_univ] at h3
  rw [h3]
  nlinarith [sq_nonneg ((R.card : ℤ) - S.card)]


/-- A witness coloring is allowed to use a different deleted edge at each x. -/
def Restricted (R : Finset V) : Prop :=
  ∀ x ∈ R, ∃ y, y ∉ R ∧ G.Adj x y ∧
    ∃ c : (G.deleteEdges {s(x,y)}).Coloring (Fin 5), ∃ p q : Fin 5, p ≠ q ∧
      ∀ v ∈ R.erase x, c v = p ∨ c v = q

omit [DecidableRel G.Adj] [Fintype V] in
lemma witness (h : ¬ G.Colorable 5) {x y : V}
    (c : (G.deleteEdges {s(x,y)}).Coloring (Fin 5)) (p : Fin 5) :
    ∃ w, G.Adj x w ∧ c w = p := by
  by_contra! no
  apply h
  refine ⟨Coloring.mk (fun v => if v = x then p else c v) ?_⟩
  intro u v e
  have uv := e.ne
  split_ifs with a b b
  · exact False.elim (uv (a.trans b.symm))
  · subst u; exact (no v e).symm
  · subst v; exact no u e.symm
  · exact c.valid (deleteEdges_adj.mpr ⟨e, by simp [a,b]⟩)

omit [DecidableRel G.Adj] [Fintype V] in
lemma binary_of_restricted {R A : Finset V} (h : ¬ G.Colorable 5)
    (res : Restricted G R) (sub : A ⊆ R) (S : Finset V)
    (cover : ∀ w, w ∈ S ∨ w ∈ A) : Binary G A S := by
  intro x hx
  obtain ⟨y,yr,_,c,p,q,pq,col⟩ := res x (sub hx)
  let d := fun v => decide (c v = p)
  have f (v : V) (hv : v ∈ A.erase x) (t : Bool) (ht : d v = t) :
      c v = if t then p else q := by
    obtain h'|h' := col v (erase_subset_erase x sub hv) <;> subst t <;> simp [d,h']
  have valid (v : V) (hv : v ∈ A.erase x) (w : V) (e : G.Adj v w) : c v ≠ c w := by
    have vx := (mem_erase.mp hv).1
    have vy : v ≠ y := fun hh => yr (hh ▸ sub (mem_of_mem_erase hv))
    exact c.valid (deleteEdges_adj.mpr ⟨e, by simp [vx,vy]⟩)
  refine ⟨d, ?_, ?_⟩
  · intro u hu v hv e he
    exact valid u hu v e ((f u hu _ he).trans (f v hv _ rfl).symm)
  · intro t
    obtain ⟨w,e,hw⟩ := witness G h c (if t then p else q)
    refine ⟨w,e, ?_, fun v hv ht edge => valid v hv w edge ((f v hv _ ht).trans hw.symm)⟩
    rcases cover w with ws|wa
    · exact Or.inl ws
    · refine Or.inr ⟨mem_erase.mpr ⟨e.ne.symm,wa⟩, ?_⟩
      cases t <;> simp [d,hw,pq.symm]

/-- At each marked vertex the other vertices of R use at most two colors.
The loss of one vertex provides a bipartition even when R contains an odd cycle. -/
theorem restricted_bound {R : Finset V} (h : ¬ G.Colorable 5) (res : Restricted G R)
    {g : ℕ} (size : G.maxDegree ≤ R.card + g) :
    4 * G.edgeFinset.card ≤ (Fintype.card V)^2 + (2*g + 6) * Fintype.card V := by
  have part : ∃ A ⊆ R, R.card ≤ A.card + 1 ∧ ∃ b, Bi G A b := by
    rcases R.eq_empty_or_nonempty with he|⟨z,hz⟩
    · subst R; exact ⟨∅, Subset.rfl, by simp, fun _ => true, by simp [Bi]⟩
    obtain ⟨c,hc,_⟩ := binary_of_restricted G h res (Subset.refl R) univ
      (fun w => Or.inl (mem_univ w)) z hz
    exact ⟨R.erase z,erase_subset _ _,(card_erase_add_one hz).symm.le,c,hc⟩
  obtain ⟨A,sub,sz,b,bi⟩ := part
  have bin := binary_of_restricted G h res sub Aᶜ (by simp [or_comm, em])
  have := cut G bi bin disjoint_compl_right (by simp) (gap := g+1) (by omega)
  nlinarith


/-- The non-bipartite set may vary with the marked vertex. -/
def Anchored (R : Finset V) : Prop :=
  ∀ x ∈ R, ∃ Y : Finset V, Disjoint R Y ∧ (∀ b, ¬ Bi G Y b) ∧
    (∃ y ∈ Y, G.Adj x y) ∧ ∀ u ∈ R.erase x, ∀ v ∈ Y, G.Adj u v

lemma two_slots {C : Finset (Fin 5)} (h : C.card ≤ 2) :
    ∃ p q : Fin 5, p ≠ q ∧ ∀ t ∈ C, t = p ∨ t = q := by
  obtain ⟨D,s,_,hd⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ C) h
    (by decide : 2 ≤ (univ : Finset (Fin 5)).card)
  obtain ⟨p,q,pq,rfl⟩ := Finset.card_eq_two.mp hd
  exact ⟨p,q,pq, fun t ht => by simpa using s ht⟩

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
lemma palette {Y : Finset V} (h : ∀ b, ¬ Bi G Y b) {c : V → Fin 5}
    (valid : ∀ v ∈ Y, ∀ w ∈ Y, G.Adj v w → c v ≠ c w) : 3 ≤ (Y.image c).card := by
  by_contra! hsmall
  obtain ⟨p,q,_,pq⟩ := two_slots (show (Y.image c).card ≤ 2 by omega)
  apply h (fun x => decide (c x = p))
  intro v hv w hw e
  have i := pq _ (mem_image_of_mem c hv)
  have j := pq _ (mem_image_of_mem c hw)
  have := valid v hv w hw e
  grind

omit [DecidableRel G.Adj] [Fintype V] in
theorem restricted_of_anchored {R : Finset V} (anc : Anchored G R)
    (crit : ∀ x y, G.Adj x y → (G.deleteEdges {s(x,y)}).Colorable 5) : Restricted G R := by
  intro x hx
  obtain ⟨Y,dj,nb,⟨y,hy,e⟩,full⟩ := anc x hx
  obtain ⟨c⟩ := crit x y e
  have no : ∀ v ∈ Y, v ≠ x := fun v hv eq => Finset.disjoint_left.mp dj (eq ▸ hx) hv
  have count := palette G nb (c := fun v => c v) (by
    intro v hv w hw he
    exact c.valid (deleteEdges_adj.mpr ⟨he, by simp [no v hv, no w hw]⟩))
  let C := Y.image (fun v => c v)
  have slots : (Cᶜ).card ≤ 2 := by
    change 3 ≤ C.card at count
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨p,q,pq,cov⟩ := two_slots slots
  refine ⟨y, Finset.disjoint_left.mp dj.symm hy, e, c, p, q, pq, ?_⟩
  intro u hu
  apply cov
  rw [mem_compl]
  rintro h
  obtain ⟨v,hv,eq⟩ := mem_image.mp h
  have ux := (mem_erase.mp hu).1
  exact c.valid (deleteEdges_adj.mpr ⟨full u hu v hv, by simp [ux,no v hv]⟩) eq.symm

theorem anchored_bound {R : Finset V} (anc : Anchored G R)
    (six : G.chromaticNumber = 6)
    (crit : ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).chromaticNumber < G.chromaticNumber)
    {g : ℕ} (size : G.maxDegree ≤ R.card + g) :
    4 * G.edgeSet.ncard ≤ (Fintype.card V)^2 + (2*g + 6) * Fintype.card V := by
  have h : ¬ G.Colorable 5 := by
    rw [← chromaticNumber_le_iff_colorable, six]
    norm_num
  have r := restricted_of_anchored G anc (by
    intro x y he
    have le := crit s(x,y) he
    rw [six, show (6 : ℕ∞) = (5 : ℕ) + (1 : ℕ∞) by norm_num, ENat.lt_natCast_add_one_iff] at le
    exact chromaticNumber_le_iff_colorable.mp le)
  have bound := restricted_bound G h r size
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at bound
  exact bound

end Shore



open SimpleGraph Finset
namespace Shore
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- A set separated from p by r, with the separating vertex included. -/
structure Sector (H : Finset V) (p r : V) (A : Finset V) : Prop where
  sub : A ⊆ H
  home : r ∈ A
  away : p ∉ A
  shut : ∀ u ∈ A, ∀ v ∈ H, G.Adj u v → u ≠ r → v ∈ A

variable {G} {H A B : Finset V} {p r s : V}

lemma fill (h : Conn G H) (sub : A ⊆ H) (a : A.Nonempty)
    (shut : ∀ u ∈ A, ∀ v ∈ H, G.Adj u v → v ∈ A) : H ⊆ A := by
  obtain ⟨z,hz⟩ := a
  intro v hv
  have he := h (fun u => decide (u ∈ A)) (by
    intro x hx y hy e
    simp only [decide_eq_decide]
    exact ⟨fun m => shut x m y hy e, fun m => shut y m x hx e.symm⟩) z (sub hz) v hv
  simpa [hz] using he

lemma Sector.disjoint (a : Sector G H p r A) (b : Sector G H p s B)
    (h : Conn G H) (hp : p ∈ H) (ra : r ∉ B) (sb : s ∉ A) : Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  have all := fill h (inter_subset_left.trans a.sub)
    (show (A ∩ B).Nonempty from ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩) (by
      intro u hu v hv e
      obtain ⟨ua,ub⟩ := mem_inter.mp hu
      exact mem_inter.mpr ⟨a.shut u ua v hv e (by rintro rfl; contradiction),
        b.shut u ub v hv e (by rintro rfl; contradiction)⟩)
  exact a.away (mem_inter.mp (all hp)).1

lemma Sector.nested (a : Sector G H p r A) (b : Sector G H p s B)
    (h : Conn G H) (hp : p ∈ H) (sa : s ∈ A) (sr : s ≠ r) : B ⊂ A := by
  have rb : r ∉ B := by
    intro rb
    have all := fill h (union_subset a.sub b.sub) ⟨r, mem_union_left _ a.home⟩ (by
      intro u hu v hv e
      by_cases ur : u = r
      · subst u; exact mem_union_right _ (b.shut r rb v hv e sr.symm)
      by_cases us : u = s
      · subst u; exact mem_union_left _ (a.shut s sa v hv e sr)
      rcases mem_union.mp hu with aa|bb
      · exact mem_union_left _ (a.shut u aa v hv e ur)
      · exact mem_union_right _ (b.shut u bb v hv e us))
    exact (mem_union.mp (all hp)).elim a.away b.away
  refine ⟨?_, fun bad => rb (bad a.home)⟩
  intro x hx
  by_contra xn
  have all := fill h (sdiff_subset.trans b.sub)
    (show (B \ A).Nonempty from ⟨x, mem_sdiff.mpr ⟨hx,xn⟩⟩) (by
      intro u hu v hv e
      obtain ⟨ub,ua⟩ := mem_sdiff.mp hu
      have vb := b.shut u ub v hv e (by rintro rfl; contradiction)
      exact mem_sdiff.mpr ⟨vb,fun va =>
        ua (a.shut v va u (b.sub ub) e.symm (by rintro rfl; contradiction))⟩)
  exact b.away (mem_sdiff.mp (all hp)).1

def Largest (G : SimpleGraph V) (H : Finset V) (p r : V) (A : Finset V) :=
  Sector G H p r A ∧ ∀ B, Sector G H p r B → B ⊆ A

omit [DecidableEq V] in
lemma largest_exists (G : SimpleGraph V) (rh : r ∈ H) (rp : r ≠ p) :
    ∃ A, Largest G H p r A := by
  classical
  let A := H.filter (fun x => ∃ T, Sector G H p r T ∧ x ∈ T)
  have incl (T) (ht : Sector G H p r T) : T ⊆ A :=
    fun x hx => mem_filter.mpr ⟨ht.sub hx,T,ht,hx⟩
  have one : Sector G H p r {r} :=
    ⟨singleton_subset_iff.mpr rh, by simp, by simp [rp.symm], by simp⟩
  refine ⟨A, ⟨filter_subset _ _, incl _ one one.home, ?_, ?_⟩,incl⟩
  · intro h
    obtain ⟨_,T,ht,t⟩ := mem_filter.mp h
    exact ht.away t
  · intro u hu v hv e ur
    obtain ⟨_,T,ht,t⟩ := mem_filter.mp hu
    exact incl T ht (ht.shut u t v hv e ur)

lemma Largest.tip (a : Largest G H p r A) (_hp : p ∈ H) (size : A.card ≤ 1) :
    r ∈ tips G H := by
  refine (mem_tips G).mpr ⟨a.1.sub a.1.home,?_⟩
  intro f hf x hx y hy
  have aux (z) (hz : z ∈ H.erase r) : f z = f p := by
    by_contra hn
    let T := H.filter (fun u => u = r ∨ f u ≠ f p)
    have ht : Sector G H p r T := by
      refine ⟨filter_subset _ _, mem_filter.mpr ⟨a.1.sub a.1.home,Or.inl rfl⟩, ?_, ?_⟩
      · intro h
        exact a.1.away (by rw [(mem_filter.mp h).2.resolve_right (by simp)]; exact a.1.home)
      · intro u hu v hv e ur
        obtain ⟨uh,u'⟩ := mem_filter.mp hu
        refine mem_filter.mpr ⟨hv, or_iff_not_imp_left.mpr fun vr => ?_⟩
        rw [← hf u (mem_erase.mpr ⟨ur,uh⟩) v (mem_erase.mpr ⟨vr,hv⟩) e]
        exact u'.resolve_left ur
    have za : z ∈ A := a.2 T ht (mem_filter.mpr ⟨mem_of_mem_erase hz, Or.inr hn⟩)
    exact (mem_erase.mp hz).1 (card_le_one.mp size z za r a.1.home)
  exact (aux x hx).trans (aux y hy).symm


structure Pairing (G : SimpleGraph V) (U : Finset V) (m : V → V) : Prop where
  inside : ∀ x ∈ U, m x ∈ U
  edge : ∀ x ∈ U, G.Adj x (m x)
  back : ∀ x ∈ U, m (m x) = x

variable {m : V → V} {U : Finset V}

lemma branch_tip {color : V → Bool} (cn : Conn G H) (bi : Bi G H color)
    (hp : p ∈ H) (mat : Pairing G U m) (ms : ∀ x ∈ U, x ∈ H → m x ∈ H)
    (a : Largest G H p r A) (sub : A ⊆ U) (out : m r ∉ A) :
    ∃ q ∈ A, q ∈ tips G H ∧ color q = color r := by
  classical
  let T := H.powerset.filter fun B => ∃ s ∈ B, Largest G H p s B ∧
    B ⊆ A ∧ color s = color r ∧ m s ∉ B
  have ha : A ∈ T := mem_filter.mpr ⟨mem_powerset.mpr a.1.sub,r,a.1.home,a,
    Subset.rfl,rfl,out⟩
  obtain ⟨D,hd,minimal⟩ := exists_min_image T Finset.card ⟨A,ha⟩
  obtain ⟨_,q,qd,d,da,eq,mq⟩ := mem_filter.mp hd
  refine ⟨q,da qd, d.tip hp ?_,eq⟩
  by_contra! big
  have ex : ∃ z ∈ D.erase q, G.Adj q z := by
    by_contra! none
    have ne : (D.erase q).Nonempty := card_pos.mp (by have := card_erase_add_one qd; omega)
    have all := fill cn ((erase_subset q D).trans d.1.sub) ne (by
      intro u hu v hv e
      exact mem_erase.mpr ⟨fun h => none u hu (h ▸ e.symm),
        d.1.shut u (mem_of_mem_erase hu) v hv e (mem_erase.mp hu).1⟩)
    exact d.1.away (mem_of_mem_erase (all hp))
  obtain ⟨z,hz,e⟩ := ex
  obtain ⟨zq,zd⟩ := mem_erase.mp hz
  have zu := sub (da zd)
  have f := mat.edge z zu
  have zh := d.1.sub zd
  have mh := ms z zu zh
  have md := d.1.shut z zd _ mh f zq
  have mn : m z ≠ q := by
    intro bad
    exact mq (by rw [← bad, mat.back z zu]; exact zd)
  obtain ⟨B,hb⟩ := largest_exists G (p := p) mh (by rintro h; exact d.1.away (h ▸ md))
  have lt := d.1.nested hb.1 cn hp md mn
  have nb : q ∉ B := by
    intro qb
    exact lt.2 (hb.1.nested d.1 cn hp qb mn.symm).1
  have nz : z ∉ B := fun zb => nb (hb.1.shut z zb q (d.1.sub qd) e.symm f.ne)
  have col : color (m z) = color r := by
    have i := bi q (d.1.sub qd) z zh e
    have j := bi z zh (m z) mh f
    rw [← eq]
    revert i j; clear * - color q z m; cases color q <;> cases color z <;> cases color (m z) <;> decide
  have mem : B ∈ T := mem_filter.mpr ⟨mem_powerset.mpr hb.1.sub,m z,hb.1.home,hb,
    lt.1.trans da,col,by rw [mat.back z zu];exact nz⟩
  exact (not_lt_of_ge (minimal B mem)) (card_lt_card lt)

lemma component (G : SimpleGraph V) (hp : p ∈ H) :
    ∃ C ⊆ H, p ∈ C ∧ Conn G C ∧ ∀ x ∈ C, ∀ v ∈ H, G.Adj x v → v ∈ C := by
  classical
  let T := H.powerset.filter fun A => p ∈ A ∧ ∀ x ∈ A, ∀ v ∈ H, G.Adj x v → v ∈ A
  have hh : H ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hp,
    fun _ _ _ hv _ => hv⟩
  obtain ⟨C,hc,minimal⟩ := exists_min_image T Finset.card ⟨H,hh⟩
  obtain ⟨ch,pc,closed⟩ := mem_filter.mp hc
  have sub := mem_powerset.mp ch
  refine ⟨C,sub,pc,?_,closed⟩
  intro f hf u hu v hv
  let A := C.filter fun x => f x = f p
  have ma : A ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((filter_subset _ _).trans sub),
      mem_filter.mpr ⟨pc,rfl⟩,?_⟩
    intro x hx w hw e
    obtain ⟨xc,fx⟩ := mem_filter.mp hx
    have wc := closed x xc w hw e
    exact mem_filter.mpr ⟨wc,(hf x xc w wc e).symm.trans fx⟩
  have eq : A = C := eq_of_subset_of_card_le (filter_subset _ _) (minimal A ma)
  have aux (x) (hx : x ∈ C) : f x = f p := (mem_filter.mp (show x ∈ A by rw [eq]; exact hx)).2
  exact (aux u hu).trans (aux v hv).symm


/-- Counts neighbors of an exterior root in the matched set. Each branch
consumes one external witness or at least L vertices of the component. -/
theorem branch_count {color : V → Bool} (cn : Conn G H) (bi : Bi G H color)
    (hp : p ∈ H) (np : p ∉ U) (mat : Pairing G U m) (ms : ∀ x ∈ U, x ∈ H → m x ∈ H)
    (X : Finset V) (xok : ∀ x ∈ X, x ∈ U ∧ x ∈ H ∧ G.Adj p x)
    (T : Finset V)
    (witnesses : ∀ q ∈ tips G H, q ∈ U → color q = color p →
      ∃ w ∈ T, G.Adj q w ∧ ∀ z ∈ H, color z = color p → G.Adj z w → z = q)
    (L : ℕ) (large : ∀ v ∈ H, v ∉ U →
      ∃ D : Finset V, D ⊆ H ∧ L ≤ D.card ∧ ∀ x ∈ D, G.Adj v x) :
    L * X.card ≤ L * T.card + H.card := by
  classical
  have take (x : V) (hx : x ∈ X) := largest_exists G
    (ms x (xok x hx).1 (xok x hx).2.1)
    (show m x ≠ p from fun h => np (h ▸ mat.inside x (xok x hx).1))
  choose A ha using take
  let D := fun x => if h : x ∈ X then A x h else ∅
  have reg (x : V) (hx : x ∈ X) : Largest G H p (m x) (D x) := by
    simp only [D,dite_eq_left hx]
    exact ha x hx
  have outside_x (x : V) (hx : x ∈ X) (z : V) (hz : z ∈ X) : z ∉ D x := by
    intro zd
    have r := (reg x hx).1
    have e := (xok z hz).2.2
    have zx : z ≠ m x := by
      intro eq
      have j := bi p hp z (xok z hz).2.1 e
      have i := bi p hp x (xok x hx).2.1 (xok x hx).2.2
      have k := bi x (xok x hx).2.1 (m x) (r.sub r.home) (mat.edge x (xok x hx).1)
      rw [← eq] at k
      exact (show ∀ a b c : Bool, a ≠ b → a ≠ c → c ≠ b → False by decide)
        _ _ _ j i k
    exact r.away (r.shut z zd p hp e.symm zx)
  have miss (x : V) (hx : x ∈ X) (z : V) (hz : z ∈ X) (ne : x ≠ z) : m z ∉ D x := by
    intro md
    apply outside_x x hx z hz
    exact (reg x hx).1.shut _ md _ (xok z hz).2.1 (mat.edge z (xok z hz).1).symm
      (fun eq => ne (by rw [← mat.back x (xok x hx).1, ← eq, mat.back z (xok z hz).1]))
  have dis (x : V) (hx : x ∈ X) (z : V) (hz : z ∈ X) (ne : x ≠ z) :
      Disjoint (D x) (D z) :=
    (reg x hx).1.disjoint (reg z hz).1 cn hp (miss z hz x hx ne.symm) (miss x hx z hz ne)
  let Y := X.filter fun x => D x ⊆ U
  let Z := X.filter fun x => ¬ D x ⊆ U
  have card : Y.card + Z.card = X.card := card_filter_add_card_filter_not _
  have small : Y.card ≤ T.card := by
    have win (x : V) (hx : x ∈ Y) :
        ∃ w ∈ T, ∃ q ∈ D x, G.Adj q w ∧ color q = color p ∧
          ∀ z ∈ H, color z = color p → G.Adj z w → z = q := by
      obtain ⟨xx, sub⟩ := mem_filter.mp hx
      have xu := (xok x xx).1
      obtain ⟨q,qd,qt,col⟩ := branch_tip cn bi hp mat ms (reg x xx) sub
        (by rw [mat.back x xu]; exact outside_x x xx x xx)
      have cq : color q = color p := by
        have i := bi p hp x (xok x xx).2.1 (xok x xx).2.2
        have j := bi x (xok x xx).2.1 (m x) (ms x xu (xok x xx).2.1) (mat.edge x xu)
        rw [col]
        exact (show ∀ a b c : Bool, a ≠ b → b ≠ c → c = a by decide) _ _ _ i j
      obtain ⟨w,wt,e,hw⟩ := witnesses q qt (sub qd) cq
      exact ⟨w,wt,q,qd,e,cq,hw⟩
    choose w wt q qd e co uniq using win
    let f x := if h : x ∈ Y then w x h else p
    apply card_le_card_of_injOn f
    · intro x hx
      change x ∈ Y at hx
      simp only [f,dite_eq_left hx]
      exact wt x hx
    · intro x hx z hz eq
      change x ∈ Y at hx
      change z ∈ Y at hz
      have h := (mem_filter.mp hx).1
      have g := (mem_filter.mp hz).1
      simp only [f,dite_eq_left hx,dite_eq_left hz] at eq
      have id := uniq z hz _ ((reg x h).1.sub (qd x hx)) (co x hx) (eq ▸ e x hx)
      by_contra ne
      exact Finset.disjoint_left.mp (dis x h z g ne) (qd x hx) (id.symm ▸ qd z hz)
  have big : L * Z.card ≤ H.card := by
    calc
      _ = ∑ _x ∈ Z, L := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ Z, (D x).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨xx, sub⟩ := mem_filter.mp hx
        obtain ⟨v,vd,nu⟩ := Finset.not_subset.mp sub
        have r := (reg x xx).1
        obtain ⟨B, bh, bl, be⟩ := large v (r.sub vd) nu
        exact bl.trans (card_le_card fun z hz => r.shut v vd z (bh hz) (be z hz)
          (fun eq => nu (eq.symm ▸ mat.inside x (xok x xx).1)))
      _ = (Z.biUnion D).card := by
        apply (Finset.card_biUnion _).symm
        exact fun x hx z hz ne => dis x (mem_filter.mp hx).1 z (mem_filter.mp hz).1 ne
      _ ≤ _ := card_le_card (biUnion_subset.mpr fun x hx => (reg x (mem_filter.mp hx).1).1.sub)
  rw [← card, mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ small) big

end Shore

open SimpleGraph Finset
namespace Shore
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
variable {U W S : Finset V} {m n : V → V} {x y : V}

def Join (G : SimpleGraph V) (U W : Finset V) := ∀ u ∈ U, ∀ v ∈ W, G.Adj u v

omit [DecidableEq V] in
lemma Join.sym (j : Join G U W) : Join G W U :=
  fun x hx y hy => (j y hy x hx).symm

omit [DecidableEq V] in
lemma Join.sep (j : Join G U W) : Disjoint U W :=
  Finset.disjoint_left.mpr fun v h k => (j v h v k).ne rfl

lemma Pairing.cap (mat : Pairing G U m) {A : Finset V} (sub : A ⊆ U)
    (indep : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) : 2 * A.card ≤ U.card := by
  have dj : Disjoint A (A.image m) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz z'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp z'
    exact indep w hw _ hz (mat.edge w (sub hw))
  have inj : Set.InjOn m ↑A := fun a ha b hb eq => by
    rw [← mat.back a (sub ha), eq, mat.back b (sub hb)]
  have h := card_le_card (union_subset sub (show A.image m ⊆ U by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact mat.inside v (sub hv)))
  rw [card_union_of_disjoint dj,card_image_of_injOn inj] at h
  omega

lemma many_colors (mat : Pairing G U m) (large : 3 ≤ U.card)
    (f : V → Fin 5) (valid : ∀ a ∈ U.erase x, ∀ b ∈ U.erase x, G.Adj a b → f a ≠ f b) :
    2 ≤ ((U.erase x).image f).card := by
  by_contra! h
  have c := mat.cap (erase_subset x U) (by
    intro a ha b hb e
    exact valid a ha b hb e (card_le_one.mp (by omega : ((U.erase x).image f).card ≤ 1)
      _ (mem_image_of_mem f ha) _ (mem_image_of_mem f hb)))
  by_cases hx : x ∈ U
  · have := card_erase_add_one hx; omega
  · rw [erase_eq_of_notMem hx] at c; omega

structure Dual (G : SimpleGraph V) (U W : Finset V) (x y : V) (f : V → Fin 5) : Prop where
  valid : ∀ u v, G.Adj u v → f u = f v → s(u,v) = s(x,y)
  same : f x = f y
  left : ((U.erase x).image f).card = 2
  right : ((W.erase y).image f).card = 2

lemma dual (j : Join G U W) (mu : Pairing G U m) (mw : Pairing G W n)
    (hu : 3 ≤ U.card) (hw : 3 ≤ W.card) (hx : x ∈ U) (hy : y ∈ W)
    (bad : ¬ G.Colorable 5) (c : (G.deleteEdges {s(x,y)}).Coloring (Fin 5)) :
    Dual G U W x y c := by
  have val (u v) (e : G.Adj u v) (eq : c u = c v) : s(u,v) = s(x,y) := by
    by_contra hn
    exact c.valid (deleteEdges_adj.mpr ⟨e,hn⟩) eq
  have eq : c x = c y := by
    by_contra h
    apply bad
    refine ⟨Coloring.mk c (fun {u v} e he => ?_)⟩
    rcases Sym2.eq_iff.mp (val u v e he) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h he
    · exact h he.symm
  have L (u) (h : u ∈ U.erase x) (v) (k : v ∈ W) : c u ≠ c v := by
    intro cf
    obtain ⟨ux,uu⟩ := mem_erase.mp h
    have vy := (j x hx v k).ne
    rcases Sym2.eq_iff.mp (val u v (j u uu v k) cf) with h'|h'
    · exact ux h'.1
    · exact vy h'.2.symm
  have R (u) (h : u ∈ W.erase y) : c u ≠ c x := by
    intro cf
    obtain ⟨uy,uw⟩ := mem_erase.mp h
    have q := (j x hx y hy).ne
    rcases Sym2.eq_iff.mp (val x u (j x hx u uw) cf.symm) with h'|h'
    · exact uy h'.2
    · exact q h'.1
  let A := (U.erase x).image c
  let B := (W.erase y).image c
  have la : 2 ≤ A.card := many_colors mu hu c (by
    intro a ha b hb e f
    have i := (mem_erase.mp ha).1
    have k := (mem_erase.mp hb).1
    exact (by simpa [i,k] using val _ _ e f : False))
  have lb : 2 ≤ B.card := many_colors mw hw c (by
    intro a ha b hb e f
    have i := (mem_erase.mp ha).1
    have k := (mem_erase.mp hb).1
    exact (by simpa [i,k] using val _ _ e f : False))
  have dj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨u,h,rfl⟩ := mem_image.mp ha
    obtain ⟨v,k,f⟩ := mem_image.mp hb
    exact L u h v (mem_of_mem_erase k) f.symm
  have no : c x ∉ A ∪ B := by
    intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨u,uh,e⟩ := mem_image.mp h
      exact L u uh y hy (e.trans eq)
    · obtain ⟨u,uh,e⟩ := mem_image.mp h
      exact R u uh e
  have count := card_le_univ (insert (c x) (A ∪ B))
  rw [card_insert_of_notMem no,card_union_of_disjoint dj,Fintype.card_fin] at count
  exact ⟨val,eq,show A.card = 2 by omega,show B.card = 2 by omega⟩

variable [DecidableRel G.Adj]

def nbr (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (w : V) :=
  U.filter (G.Adj w)

abbrev heavy (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (w : V) :=
  U.card + 2 < 2 * (nbr G U w).card

variable {f : V → Fin 5}

omit [DecidableRel G.Adj] in
lemma Dual.sym (d : Dual G U W x y f) : Dual G W U y x f :=
  ⟨fun u v h e => (d.valid u v h e).trans (Sym2.eq_swap),d.same.symm,d.right,d.left⟩

lemma high_hits (mu : Pairing G U m) (d : Dual G U W x y f) {w : V}
    (hi : heavy G U w) (t : Fin 5) (ht : t ∈ (U.erase x).image f) :
    ∃ z ∈ U.erase x, G.Adj w z ∧ f z = t := by
  by_contra! none
  let A := (nbr G U w).erase x
  have sub : A ⊆ U.erase x := erase_subset_erase x (filter_subset _ _)
  have no (v) (hv : v ∈ A) : f v ≠ t :=
    none v (sub hv) (mem_filter.mp (mem_of_mem_erase hv)).2
  have count := mu.cap (sub.trans (erase_subset _ _)) (by
    intro a ha b hb e
    have small : (((U.erase x).image f).erase t).card ≤ 1 := by
      have := card_erase_add_one ht
      have := d.left
      omega
    have eq := card_le_one.mp small _ (mem_erase.mpr ⟨no a ha,mem_image_of_mem f (sub ha)⟩)
      _ (mem_erase.mpr ⟨no b hb,mem_image_of_mem f (sub hb)⟩)
    have i := (mem_erase.mp (sub ha)).1
    have k := (mem_erase.mp (sub hb)).1
    simpa [i,k] using d.valid _ _ e eq)
  unfold heavy at hi
  by_cases hw : x ∈ nbr G U w
  · have := card_erase_add_one hw; unfold A at count; omega
  · unfold A at count; rw [erase_eq_of_notMem hw] at count; omega


omit [DecidableRel G.Adj] in
lemma avoid (j : Join G U W) (d : Dual G U W x y f) (hy : y ∈ W) (hx : x ∈ U) :
    (U.erase x).image f = (W.image f)ᶜ := by
  have two : f y ∉ (W.erase y).image f := by
    intro h
    obtain ⟨w,hw,e⟩ := mem_image.mp h
    have ne := (mem_erase.mp hw).1
    have xy := (j x hx y hy).ne
    simpa [ne,xy] using d.valid _ _ (j x hx w (mem_of_mem_erase hw)) (d.same.trans e.symm)
  have size : (W.image f).card = 3 := by
    conv_lhs => rw [← insert_erase hy, image_insert,card_insert_of_notMem two,d.right]
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    rw [mem_compl]
    intro h
    obtain ⟨w,hw,eq⟩ := mem_image.mp h
    have ux := (mem_erase.mp hu).1
    have uy := (j u (mem_of_mem_erase hu) y hy).ne
    simpa [ux,uy] using d.valid _ _ (j u (mem_of_mem_erase hu) w hw) eq.symm
  · rw [card_compl,size,Fintype.card_fin,d.left]

lemma confined (j : Join G U W) (mw : Pairing G W n) (d : Dual G U W x y f)
    (hy : y ∈ W) (hx : x ∈ U) {w : V} (wu : w ∉ U) (hw : heavy G W w) (e : G.Adj w y) :
    f w ∈ (U.erase x).image f := by
  rw [avoid j d hy hx,mem_compl]
  intro h
  have wx : w ≠ x := fun eq => wu (eq.symm ▸ hx)
  have wy := e.ne
  obtain ⟨u,hu,eq⟩ := mem_image.mp h
  by_cases uy : u = y
  · subst u; simpa [wx,wy] using d.valid _ _ e eq.symm
  obtain ⟨z,_,he,hz⟩ := high_hits mw d.sym (w:=w) hw (f w)
    (mem_image.mpr ⟨u,mem_erase.mpr ⟨uy,hu⟩,eq⟩)
  simpa [wx,wy] using d.valid _ _ he hz.symm

lemma excludes (mu : Pairing G U m) (d : Dual G U W x y f)
    (hy : y ∈ W) (j : Join G U W) (hx : x ∈ U) {w : V} (wu : w ∉ U)
    (hw : f w ∈ (U.erase x).image f) : w ∉ W ∧ ¬ heavy G U w := by
  have no : w ∉ W := by
    rw [avoid j d hy hx,mem_compl] at hw
    exact fun h => hw (mem_image_of_mem f h)
  refine ⟨no,fun hi => ?_⟩
  obtain ⟨z,_,e,hz⟩ := high_hits mu d hi (f w) hw
  have wx : w ≠ x := fun eq => wu (eq.symm ▸ hx)
  have wy : w ≠ y := fun eq => no (eq.symm ▸ hy)
  simpa [wx,wy] using d.valid _ _ e hz.symm

structure Core (G : SimpleGraph V) (U W S : Finset V) (m n : V → V) : Prop where
  bad : ¬ G.Colorable 5
  crit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u,v)}).Colorable 5
  join : Join G U W
  left : Pairing G U m
  right : Pairing G W n
  large : 3 ≤ U.card
  equal : U.card = W.card
  sep : Disjoint U S
  sep' : Disjoint W S
  cover : ∀ v, v ∈ U ∨ v ∈ W ∨ v ∈ S

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma Core.sym (k : Core G U W S m n) : Core G W U S n m :=
  ⟨k.bad,k.crit,k.join.sym,k.right,k.left,k.equal ▸ k.large,k.equal.symm,k.sep',k.sep,
    fun v => by have := k.cover v; tauto⟩

omit [DecidableRel G.Adj] in
lemma Core.give (k : Core G U W S m n) (hx : x ∈ U) (hy : y ∈ W) :
    ∃ c : (G.deleteEdges {s(x,y)}).Coloring (Fin 5), Dual G U W x y c := by
  obtain ⟨c⟩ := k.crit x y (k.join x hx y hy)
  exact ⟨c,dual k.join k.left k.right k.large k.sym.large hx hy k.bad c⟩

def group (G : SimpleGraph V) [DecidableRel G.Adj] (S W : Finset V) :=
  S.filter (heavy G W)

lemma no_overlap (k : Core G U W S m n) : Disjoint (group G S W) (group G S U) := by
  apply Finset.disjoint_left.mpr
  intro w a b
  obtain ⟨ws,wh⟩ := mem_filter.mp a
  have hw : w ∉ U := Finset.disjoint_left.mp k.sep.symm ws
  obtain ⟨x,hx⟩ := card_pos.mp (by have := k.large; omega : 0 < U.card)
  have pos : 0 < (nbr G W w).card := by unfold heavy at wh; omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  obtain ⟨yw,wy⟩ := mem_filter.mp hy
  obtain ⟨c,d⟩ := k.give hx yw
  exact (excludes k.left d yw k.join hx hw
    (confined k.join k.right d yw hx hw wh wy)).2 (mem_filter.mp b).2


variable {H A : Finset V}

lemma on_core (k : Core G U W S m n) (hy : y ∈ W)
    (sub : H ⊆ U ∪ nbr G (group G S W) y) (hx : x ∈ U) :
    ∃ b, Bi G (H.erase x) b ∧
      ∀ t : Bool, ∃ w, G.Adj x w ∧ w ∈ U ∪ (S \ group G S U) ∧
        (w ∈ H.erase x → b w = t) ∧ ∀ z ∈ H.erase x, b z = t → ¬ G.Adj z w := by
  obtain ⟨c,d⟩ := k.give hx hy
  obtain ⟨p,q,pq,eq⟩ := card_eq_two.mp d.left
  have clean (v) (vh : v ∈ H) : v ∉ W := by
    rcases mem_union.mp (sub vh) with vu|va
    · exact Finset.disjoint_left.mp k.join.sep vu
    · exact Finset.disjoint_left.mp k.sep'.symm (mem_filter.mp (mem_filter.mp va).1).1
  let b := fun v => decide (c v = p)
  let code := fun t : Bool => if t then p else q
  have decoded (z) (hz : z ∈ H.erase x) : c z = code (b z) := by
    obtain ⟨zx,zh⟩ := mem_erase.mp hz
    have hz' : c z ∈ (U.erase x).image c := by
      rcases mem_union.mp (sub zh) with zu|za
      · exact mem_image_of_mem c (mem_erase.mpr ⟨zx,zu⟩)
      obtain ⟨sg,ye⟩ := mem_filter.mp za
      obtain ⟨zs,heavy'⟩ := mem_filter.mp sg
      exact confined k.join k.right d hy hx (Finset.disjoint_left.mp k.sep.symm zs)
        heavy' ye.symm
    rw [eq,mem_insert,mem_singleton] at hz'
    rcases hz' with h|h <;> simp [code,b,h,pq.symm]
  have valid (u) (hu : u ∈ H.erase x) (v) (e : G.Adj u v) : c u ≠ c v := by
    intro he
    have ux := (mem_erase.mp hu).1
    have uy : u ≠ y := fun h => clean u (mem_of_mem_erase hu) (h.symm ▸ hy)
    simpa [ux,uy] using d.valid u v e he
  refine ⟨b, ?_, ?_⟩
  · intro u hu v hv e he
    apply valid u hu v e
    rw [decoded _ hu,decoded _ hv,he]
  intro t
  obtain ⟨w,e,hw⟩ := witness G k.bad c (code t)
  have wf : c w ∈ (U.erase x).image c := by rw [hw,eq]; cases t <;> simp [code]
  refine ⟨w,e,?_,?_,?_⟩
  · by_cases wu : w ∈ U
    · exact mem_union_left _ wu
    obtain ⟨ww,low⟩ := excludes k.left d hy k.join hx wu wf
    exact mem_union_right _ (mem_sdiff.mpr ⟨((k.cover w).resolve_left wu).resolve_left ww,
      fun h => low (mem_filter.mp h).2⟩)
  · intro _
    cases t <;> simp [b,hw,code,pq.symm]
  · intro v hv h e'
    apply valid v hv w e'
    rw [decoded _ hv,h,hw]

lemma core_witness (k : Core G U W S m n) {C : Finset V} (hy : y ∈ W)
    (sub : H ⊆ U ∪ nbr G (group G S W) y)
    (ch : C ⊆ H) (cl : ∀ u ∈ C, ∀ v ∈ H, G.Adj u v → v ∈ C)
    {b : V → Bool} (bi : Bi G C b)
    {q : V} (qt : q ∈ tips G C) (qu : q ∈ U) :
    ∃ w ∈ (U ∪ (S \ group G S U)) \ H, G.Adj q w ∧
      ∀ z ∈ C, b z = b q → G.Adj z w → z = q := by
  obtain ⟨qc,cn⟩ := (mem_tips G).mp qt
  have inc := erase_subset_erase q ch
  obtain ⟨c,hc,hw⟩ := on_core k hy sub qu
  obtain ⟨t,ht⟩ := align G cn (b:=b) (c:=c)
    (fun u hu v hv => bi u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
    (fun u hu v hv => hc u (inc hu) v (inc hv)) (b q)
  obtain ⟨w,e,wm,wt,wn⟩ := hw t
  refine ⟨w, mem_sdiff.mpr ⟨wm,?_⟩, e, ?_⟩
  · intro wh
    have wc := cl _ qc _ wh e
    exact bi w wc q qc e.symm ((ht w (mem_erase.mpr ⟨e.ne.symm,wc⟩)).mp
      (wt (mem_erase.mpr ⟨e.ne.symm,wh⟩)))
  · intro z zc zb ze
    by_contra zn
    have mem := mem_erase.mpr ⟨zn,zc⟩
    exact wn z (inc mem) ((ht _ mem).mpr zb) ze


variable [Fintype V]

lemma branch_budget (k : Core G U W S m n) (hy : y ∈ W)
    (sub : H ⊆ U ∪ nbr G (group G S W) y) {b : V → Bool} (bi : Bi G H b)
    (ms : ∀ u ∈ U, u ∈ H → m u ∈ H)
    (L : ℕ) (large : ∀ v ∈ H, v ∉ U → L ≤ (nbr G H v).card)
    {p : V} (hp : p ∈ H) (np : p ∉ U) :
    L * (nbr G U p).card ≤
      L * ((U ∪ (S \ group G S U)) \ H).card + Fintype.card V + L * (U \ H).card := by
  obtain ⟨C,ch,pc,cn,cl⟩ := component G hp
  let X := (nbr G U p) ∩ H
  have xok (x) (hx : x ∈ X) : x ∈ U ∧ x ∈ C ∧ G.Adj p x := by
    obtain ⟨xu,xh⟩ := mem_inter.mp hx
    obtain ⟨xu,e⟩ := mem_filter.mp xu
    exact ⟨xu,cl _ pc _ xh e,e⟩
  have bc : Bi G C b := fun u hu v hv => bi u (ch hu) v (ch hv)
  have mc (u) (hu : u ∈ U) (uc : u ∈ C) := cl u uc _ (ms u hu (ch uc)) (k.left.edge u hu)
  have res := branch_count cn bc pc np k.left mc X xok ((U ∪ (S \ group G S U)) \ H)
    (fun q qt qu qp => by
      obtain ⟨w,wt,e,f⟩ := core_witness k hy sub ch cl bc qt qu
      exact ⟨w,wt,e,fun z zc zb => f z zc (zb.trans qp.symm)⟩) L
    (fun v vc nv => ⟨nbr G H v,
      fun u hu => cl v vc u (mem_filter.mp hu).1 (mem_filter.mp hu).2,
      large v (ch vc) nv,fun u hu => (mem_filter.mp hu).2⟩)
  have count : (nbr G U p).card ≤ X.card + (U \ H).card := by
    apply le_trans _ (card_union_le X (U \ H))
    apply card_le_card
    intro z hz
    by_cases h : z ∈ H
    · exact mem_union_left _ (mem_inter.mpr ⟨hz,h⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hz).1,h⟩)
  have t := Nat.mul_le_mul_left L count
  rw [mul_add] at t
  have := card_le_univ C
  omega

omit [DecidableEq V] [Fintype V] in
lemma sum_nbr (G : SimpleGraph V) [DecidableRel G.Adj] (D E : Finset V) :
    edges G D E = ∑ x ∈ D, (nbr G E x).card :=
  sum_congr rfl fun x _ => by rw [sum_boole,Nat.cast_id];rfl

theorem row (k : Core G U W S m n) (hy : y ∈ W) (L : ℕ) :
    ∃ t ≤ (group G S W).card, t + (group G S U).card ≤ S.card ∧
      L * edges G (nbr G (group G S W) y) U ≤
        L * (t * (S.card - (group G S U).card - t)) +
        Fintype.card V * (Fintype.card V + (L+3)^2) := by
  obtain ⟨x,hx⟩ := card_pos.mp (by have := k.large; omega : 0 < U.card)
  let A := nbr G (group G S W) y
  let B := group G S U
  let P := (U.erase x).erase (m x)
  let T := A.filter fun p => L ≤ (nbr G P p).card
  let H := P ∪ T
  have ta : T ⊆ A := filter_subset _ _
  have aw : A ⊆ group G S W := filter_subset _ _
  have sg : group G S W ⊆ S := filter_subset _ _
  have ts := ta.trans (aw.trans sg)
  have bs : B ⊆ S := filter_subset _ _
  have pu : P ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
  have ht : Disjoint U T := Disjoint.mono_right ts k.sep
  have tb : Disjoint T B := Disjoint.mono_left (ta.trans aw) (no_overlap k)
  have sub : H ⊆ U ∪ A := union_subset_union pu ta
  have count : P.card + 2 = U.card := by
    have := card_erase_add_one (mem_erase.mpr ⟨(k.left.edge x hx).ne.symm,
      k.left.inside x hx⟩ : m x ∈ U.erase x)
    have := card_erase_add_one hx
    unfold P; omega
  have outside : (U \ H).card ≤ 2 := by
    have g : U \ H ⊆ U \ P := sdiff_subset_sdiff (Subset.refl _) subset_union_left
    have := card_le_card g
    rw [card_sdiff_of_subset pu] at this
    omega
  have hc : H.card = P.card + T.card := card_union_of_disjoint (Disjoint.mono_left pu ht)
  have ds : T ⊆ S \ B := fun z hz => mem_sdiff.mpr ⟨ts hz,Finset.disjoint_left.mp tb hz⟩
  have dt := card_le_card ds
  rw [card_sdiff_of_subset bs] at dt
  have bound : T.card + B.card ≤ S.card := by have := card_le_card bs; omega
  have size : ((U ∪ (S \ B)) \ H).card = S.card - B.card - T.card + 2 := by
    have incl : H ⊆ U ∪ (S \ B) := union_subset_union pu ds
    rw [card_sdiff_of_subset incl,card_union_of_disjoint (Disjoint.mono_right sdiff_subset k.sep),
      card_sdiff_of_subset bs]
    omega
  have ms : ∀ u ∈ U, u ∈ H → m u ∈ H := by
    intro u hu uh
    have up := (mem_union.mp uh).resolve_right (Finset.disjoint_left.mp ht hu)
    obtain ⟨ne,ux⟩ := mem_erase.mp up
    exact mem_union_left _ (mem_erase.mpr
      ⟨fun h => (mem_erase.mp ux).1 (by rw [← k.left.back u hu,h,k.left.back x hx]),
       mem_erase.mpr ⟨fun h => ne (by rw [← k.left.back u hu,h]),k.left.inside u hu⟩⟩)
  have lg : ∀ v ∈ H, v ∉ U → L ≤ (nbr G H v).card := by
    intro v vh vu
    have vt := (mem_union.mp vh).resolve_left (fun h => vu (pu h))
    exact (mem_filter.mp vt).2.trans (card_le_card (filter_subset_filter _ subset_union_left))
  have xx : x ∉ H := fun h =>
    (mem_union.mp h).elim (fun p => (mem_erase.mp (mem_of_mem_erase p)).1 rfl)
    (Finset.disjoint_left.mp ht hx)
  obtain ⟨b,bi,_⟩ := on_core k hy sub hx
  rw [erase_eq_of_notMem xx] at bi
  have localBound (p) (hp : p ∈ T) :
      L * (nbr G U p).card ≤ L * (S.card - B.card - T.card) + Fintype.card V + 4*L := by
    have ne := Finset.disjoint_left.mp ht.symm hp
    have e := branch_budget k hy sub bi ms L lg (mem_union_right P hp) ne
    change L * _ ≤ L * ((U ∪ (S \ B)) \ H).card + _ + _ at e
    rw [size,mul_add] at e
    have := Nat.mul_le_mul_left L outside
    omega
  refine ⟨T.card,card_le_card (ta.trans aw),bound,?_⟩
  change L * edges G A U ≤ L * (T.card * (S.card - B.card - T.card)) + _
  rw [sum_nbr, mul_sum, ← sum_sdiff ta]
  have low := sum_le_card_nsmul (A \ T) (fun p => L * (nbr G U p).card) (L * (L+2)) (by
    intro p hp
    obtain ⟨pa,pt⟩ := mem_sdiff.mp hp
    have small : (nbr G P p).card < L := lt_of_not_ge (fun e => pt (mem_filter.mpr ⟨pa,e⟩))
    have cover : nbr G U p ⊆ nbr G P p ∪ (U \ P) := by
      intro z hz
      obtain ⟨zu,e⟩ := mem_filter.mp hz
      by_cases h : z ∈ P
      · exact mem_union_left _ (mem_filter.mpr ⟨h,e⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨zu,h⟩)
    have g := (card_le_card cover).trans (card_union_le _ _)
    rw [card_sdiff_of_subset pu] at g
    exact Nat.mul_le_mul_left L (by omega))
  have high := sum_le_card_nsmul T (fun p => L * (nbr G U p).card) _ localBound
  simp only [smul_eq_mul] at low high
  have c1 := Nat.mul_le_mul_right (L * (L+2)) (card_le_univ (A \ T))
  have c2 := Nat.mul_le_mul_right (Fintype.card V + 4*L) (card_le_univ T)
  nlinarith


lemma quad {t u a b s : ℕ} (ht : t ≤ a) (hu : u ≤ b)
    (ts : t + b ≤ s) (us : u + a ≤ s) :
    4 * (t * (s-b-t) + u * (s-a-u)) ≤ s^2 := by
  have t1 := Nat.mul_le_mul_left t (show s-b-t ≤ s-t-u by omega)
  have u1 := Nat.mul_le_mul_left u (show s-a-u ≤ s-t-u by omega)
  have h : t + u + (s-t-u) = s := by omega
  calc
    _ ≤ 4*((t+u)*(s-t-u)) := by rw [add_mul];omega
    _ ≤ (t + u + (s-t-u))^2 := by
      have aux (i j : ℕ) : 4*(i*j) ≤ (i+j)^2 := by nlinarith [sq_nonneg ((i : ℤ) - j)]
      exact aux _ _
    _ = _ := by rw [h]

def bill (G : SimpleGraph V) [DecidableRel G.Adj] (S W U : Finset V) (y : V) :=
  edges G (nbr G (group G S W) y) U

def err (v L : ℕ) := v * (v + (L+3)^2)

lemma dual_rows (k : Core G U W S m n) (L : ℕ) (hx : x ∈ U) (hy : y ∈ W) :
    4 * L * (bill G S W U y + bill G S U W x) ≤
      L * S.card^2 + 8 * err (Fintype.card V) L := by
  obtain ⟨t,ta,ts,e⟩ := row k hy L
  obtain ⟨u,ub,us,f⟩ := row k.sym hx L
  have q := Nat.mul_le_mul_left L (quad ta ub ts us)
  unfold bill err
  nlinarith only [e,f,q]

lemma sum_bills (k : Core G U W S m n) (L : ℕ) :
    4 * L * ((∑ y ∈ W, bill G S W U y) + ∑ x ∈ U, bill G S U W x) ≤
      U.card * (L * S.card^2 + 8 * err (Fintype.card V) L) := by
  let e := L * S.card^2 + 8 * err (Fintype.card V) L
  have h (x) (hx : x ∈ U) := sum_le_card_nsmul W
    (fun y => 4*L*(bill G S W U y + bill G S U W x)) e (fun y hy => dual_rows k L hx hy)
  have g := sum_le_sum h
  simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← k.equal] at g
  apply Nat.le_of_mul_le_mul_left _ (show 0 < U.card by have := k.large; omega)
  unfold e at g
  nlinarith only [g]

omit [DecidableEq V] [Fintype V] in
lemma unfold_bills (G : SimpleGraph V) [DecidableRel G.Adj] (S W U : Finset V) :
    (∑ y ∈ W, bill G S W U y) =
      ∑ w ∈ S, if heavy G W w then (nbr G W w).card * (nbr G U w).card else 0 := by
  unfold bill
  simp_rw [sum_nbr, nbr, group, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : heavy G W w
  · simp only [ite_eq_left h]
    rw [← sum_filter, sum_const,smul_eq_mul]
    congr 2
    ext y
    simp [adj_comm]
  · simp [h]


omit [DecidableEq V] [Fintype V] in
lemma charge_scalar (e : U.card = W.card) (v : V) :
    U.card * ((nbr G U v).card + (nbr G W v).card) ≤
      U.card * (U.card + 2) +
      (if heavy G W v then (nbr G W v).card * (nbr G U v).card else 0) +
      (if heavy G U v then (nbr G U v).card * (nbr G W v).card else 0) := by
  have lu : (nbr G U v).card ≤ U.card := card_filter_le _ _
  have lw : (nbr G W v).card ≤ U.card := (card_filter_le _ _).trans e.symm.le
  have h (u w a : ℕ) (g : u ≤ a) (j : w ≤ a) : a*(u+w) ≤ a*a+w*u := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le g
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le j
    nlinarith [congrArg (fun t => t * k) hi,congrArg (fun t => t * a) hk,
      congrArg (fun t => t * u) hk]
  have z := h _ _ _ lu lw
  split_ifs with h1 h2 h2
  · nlinarith
  · nlinarith
  · nlinarith
  · unfold heavy at h1 h2
    exact Nat.mul_le_mul_left U.card (show (nbr G U v).card + (nbr G W v).card ≤ U.card + 2 by
      omega) |>.trans (by simp)

theorem external_bound (k : Core G U W S m n) (L : ℕ) :
    4 * L * (edges G S U + edges G S W) ≤
      4 * L * (S.card * (U.card + 2)) + L * S.card^2 + 8 * err (Fintype.card V) L := by
  have h := sum_le_sum (s:=S) (fun v _ => charge_scalar (G:=G) k.equal v)
  simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← unfold_bills] at h
  have f := sum_bills k L
  rw [sum_nbr,sum_nbr]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < U.card by have := k.large; omega)
  nlinarith only [Nat.mul_le_mul_left (4*L) h, f]

omit [DecidableEq V] [Fintype V] in
lemma edges_le (G : SimpleGraph V) [DecidableRel G.Adj] (U W : Finset V) :
    edges G U W ≤ U.card * W.card := by
  rw [sum_nbr]
  simpa using sum_le_card_nsmul U (fun x => (nbr G W x).card) W.card
    (fun _ _ => card_filter_le _ _)

lemma total (k : Core G U W S m n) :
    Fintype.card V = 2*U.card+S.card ∧
      2 * G.edgeFinset.card ≤
      edges G S S + edges G U U + edges G W W +
        2 * (edges G S U + edges G S W) + 2 * U.card^2 := by
  have dis := k.join.sep
  have sep : Disjoint S (U ∪ W) := disjoint_union_right.mpr ⟨k.sep.symm,k.sep'.symm⟩
  have un : S ∪ (U ∪ W) = univ := eq_univ_of_forall (fun v => by
    have := k.cover v
    simp only [mem_union]
    tauto)
  constructor
  · have eq := card_union_of_disjoint sep
    rw [un,card_univ,card_union_of_disjoint dis,← k.equal] at eq
    omega
  · have eq : edges G univ univ = 2 * G.edgeFinset.card := by
      rw [all_edges, sum_degrees_eq_twice_card_edges]
    rw [← un, add_left G sep, add_right G sep, add_right G sep, flip G (U ∪ W) S,
      add_right G dis, add_left G dis, add_right G dis, add_right G dis,flip G W U] at eq
    have le := edges_le G U W
    rw [← k.equal] at le
    nlinarith only [eq,le]

theorem matched_bound (k : Core G U W S m n) (L : ℕ) :
    4 * L * G.edgeSet.ncard ≤ L * (Fintype.card V)^2 +
      2 * L * (edges G S S + edges G U U + edges G W W) +
      8 * L * S.card + 8 * err (Fintype.card V) L := by
  obtain ⟨size,count⟩ := total k
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at count
  have cross := external_bound k L
  nlinarith only [Nat.mul_le_mul_left (2*L) count,cross,
    congrArg (fun z => L*z^2) size]

end Shore


open SimpleGraph Finset
namespace Shore
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
variable {U K S T W : Finset V} {p x : V} {b : V → Bool}

/-- The anchor edge confines U to three colors. The two vertices
seen by p and q, together with the deleted edge, show q avoids all three. -/
def Pivot (G : SimpleGraph V) (U K : Finset V) (p : V) : Prop :=
  ∃ x ∈ U, (∀ q ∈ K, G.Adj q x) ∧
    ∃ a b, a ≠ p ∧ b ≠ p ∧ G.Adj a b ∧ (∀ u ∈ U, G.Adj u a ∧ G.Adj u b) ∧
      ∀ q ∈ K.erase p, ∃ i ∈ U.erase x, ∃ j ∈ U.erase x,
        G.Adj i j ∧ G.Adj p i ∧ G.Adj p j ∧ G.Adj q i ∧ G.Adj q j

lemma split_palette (bad : ¬ G.Colorable 5)
    (crit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u,v)}).Colorable 5)
    (dj : Disjoint K U) (pk : p ∈ K) (pivot : Pivot G U K p) :
    ∃ x ∈ U, ∃ c : (G.deleteEdges {s(p,x)}).Coloring (Fin 5), ∃ i j : Fin 5,
      i ≠ j ∧ (∀ u ∈ U, c u ≠ i ∧ c u ≠ j) ∧ ∀ q ∈ K.erase p, c q = i ∨ c q = j := by
  obtain ⟨x,xu,all,a,b,ap,bp,ab,anc,shared⟩ := pivot
  obtain ⟨c⟩ := crit p x (all p pk)
  have off (u v) (e : G.Adj u v) (eq : c u = c v) : s(u,v) = s(p,x) := by
    by_contra h
    exact c.valid (deleteEdges_adj.mpr ⟨e,h⟩) eq
  have eq : c p = c x := by
    by_contra neq
    apply bad
    refine ⟨Coloring.mk c (fun {u v} e h => ?_)⟩
    rcases Sym2.eq_iff.mp (off u v e h) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact neq h
    · exact neq h.symm
  have safe (u v) (up : u ≠ p) (vp : v ≠ p) (e : G.Adj u v) : c u ≠ c v := by
    intro h
    simpa [up,vp] using off u v e h
  have ext (u) (hu : u ∈ U) : u ≠ p :=
    fun h => Finset.disjoint_left.mp dj pk (h ▸ hu)
  have cl (u) (hu : u ∈ U) : c u ≠ c a ∧ c u ≠ c b :=
    ⟨safe _ _ (ext u hu) ap (anc u hu).1, safe _ _ (ext u hu) bp (anc u hu).2⟩
  refine ⟨x,xu,c,c a,c b,safe a b ap bp ab,cl,?_⟩
  intro q hq
  obtain ⟨i,hi,j,hj,ij,pi,pj,qi,qj⟩ := shared q hq
  obtain ⟨ix,iu⟩ := mem_erase.mp hi
  obtain ⟨jx,ju⟩ := mem_erase.mp hj
  have qp := (mem_erase.mp hq).1
  have free (u) (ux : u ≠ x) (pu : G.Adj p u) : c x ≠ c u := by
    intro h
    have := off p u pu (eq.trans h)
    simp [ux,pu.ne.symm] at this
  have size := card_le_univ ({c q,c x,c i,c j,c a,c b} : Finset (Fin 5))
  by_contra! h
  simp [h.1,h.2, safe _ _ qp (ext x xu) (all q (mem_of_mem_erase hq)),
    safe _ _ qp (ext i iu) qi,safe _ _ qp (ext j ju) qj,free i ix pi,free j jx pj,
    (cl x xu).1,(cl x xu).2,(cl i iu).1,(cl i iu).2,(cl j ju).1,(cl j ju).2,
    safe i j (ext i iu) (ext j ju) ij,safe a b ap bp ab] at size

lemma pivot_witness (bad : ¬ G.Colorable 5)
    (crit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u,v)}).Colorable 5)
    (dj : Disjoint K U) (bi : Bi G K b) (pt : p ∈ tips G K) (pivot : Pivot G U K p)
    (cover : ∀ w, G.Adj p w → w ∈ K ∨ w ∈ U ∨ w ∈ S) :
    ∃ w ∈ S, G.Adj p w ∧ ∀ z ∈ K, b z = b p → G.Adj z w → z = p := by
  obtain ⟨pk,cn⟩ := (mem_tips G).mp pt
  obtain ⟨x,xu,c,i,j,neq,avoidU,two⟩ := split_palette bad crit dj pk pivot
  let d := fun v => decide (c v = i)
  let code := fun t : Bool => if t then i else j
  have decode (z) (hz : z ∈ K.erase p) : c z = code (d z) := by
    by_cases h : c z = i
    · simp [code,d,h]
    · simpa [code,d,h] using (two z hz).resolve_left h
  have safe (v) (hv : v ∈ K.erase p) (w) (e : G.Adj v w) : c v ≠ c w := by
    have vp := (mem_erase.mp hv).1
    have vx : v ≠ x := fun h => Finset.disjoint_left.mp dj (mem_of_mem_erase hv) (h.symm ▸ xu)
    exact c.valid (deleteEdges_adj.mpr ⟨e,by simp [vp,vx]⟩)
  have col : Bi G (K.erase p) d := by
    intro v hv w hw e h
    exact safe v hv w e ((decode v hv).trans ((congrArg code h).trans (decode w hw).symm))
  obtain ⟨t,ht⟩ := align G cn (b:=b)
    (fun u hu v hv => bi u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)) col (b p)
  obtain ⟨w,e,hw⟩ := witness G bad c (code t)
  have noU : w ∉ U := by
    intro hu
    cases t
    · exact (avoidU w hu).2 hw
    · exact (avoidU w hu).1 hw
  have noK : w ∉ K := by
    intro hk
    have hm := mem_erase.mpr ⟨e.ne.symm,hk⟩
    have dt : d w = t := by
      cases t
      · simp [d,show c w = j from hw,neq.symm]
      · simp [d,show c w = i from hw]
    exact bi p pk w hk e ((ht w hm).mp dt).symm
  refine ⟨w,((cover w e).resolve_left noK).resolve_left noU,e,?_⟩
  intro z zk zb ze
  by_contra ne
  have hm := mem_erase.mpr ⟨ne,zk⟩
  exact safe z hm w ze ((decode z hm).trans ((congrArg code ((ht z hm).mpr zb)).trans hw.symm))

variable [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
def Private (G : SimpleGraph V) (K S T : Finset V) (b : V → Bool) : Prop :=
  ∀ p ∈ T, ∃ w ∈ S, G.Adj p w ∧ ∀ z ∈ K, b z = b p → G.Adj z w → z = p

lemma holes_side (sub : T ⊆ K) (pr : Private G K S T b)
    {w} (wk : w ∈ K) :
    (T.filter fun z => b z = b w).card ≤ holes G S w + 1 := by
  let X := T.filter fun z => b z = b w
  have lab (p) (hp : p ∈ X.erase w) := mem_filter.mp (mem_of_mem_erase hp : p ∈ X)
  have get (p) (hp : p ∈ X.erase w) := pr p (lab p hp).1
  choose v vs vp uniq using get
  let f p := if h : p ∈ X.erase w then v p h else w
  have le : (X.erase w).card ≤ holes G S w := by
    apply card_le_card_of_injOn f
    · intro p hp
      change p ∈ X.erase w at hp
      simp only [f,dite_eq_left hp]
      exact mem_filter.mpr ⟨vs p hp,fun h => (mem_erase.mp hp).1
        (uniq p hp w wk (lab p hp).2.symm h).symm⟩
    · intro p hp q hq h
      change p ∈ X.erase w at hp
      change q ∈ X.erase w at hq
      simp only [f,dite_eq_left hp,dite_eq_left hq] at h
      exact uniq q hq p (sub (lab p hp).1)
        ((lab p hp).2.trans (lab q hq).2.symm) (h ▸ vp p hp)
  change X.card ≤ _
  by_cases h : w ∈ X
  · have := card_erase_add_one h; omega
  · rw [erase_eq_of_notMem h] at le; omega

lemma matched_holes {m : V → V} (bi : Bi G K b) (sub : T ⊆ K) (pr : Private G K S T b)
    (wk : W ⊆ K) (mw : Pairing G W m) :
    W.card * T.card + 2 * edges G W S ≤ 2 * W.card * (S.card+1) := by
  have pair (w) (hw : w ∈ W) :
      T.card ≤ holes G S w + holes G S (m w) + 2 := by
    have ne := bi w (wk hw) _ (wk (mw.inside w hw)) (mw.edge w hw)
    have h := holes_side sub pr (wk hw)
    have j := holes_side sub pr (wk (mw.inside w hw))
    have same : (T.filter fun z => b z = b (m w)) = T.filter fun z => ¬ b z = b w := by
      ext z
      simp only [mem_filter]
      have := (show ∀ x y z : Bool, x ≠ y → (z = y ↔ ¬ z = x) by decide) _ _ (b z) ne
      rw [this]
    rw [same] at j
    have := card_filter_add_card_filter_not (s:=T) (fun z => b z = b w)
    omega
  have mt : (∑ w ∈ W, holes G S (m w)) = ∑ w ∈ W, holes G S w := by
    apply sum_bij' (fun w _ => m w) (fun w _ => m w)
    · exact mw.inside
    · exact mw.inside
    · exact mw.back
    · exact mw.back
    · intros; rfl
  have h := sum_le_sum pair
  rw [sum_const,sum_add_distrib,sum_const,sum_add_distrib,mt] at h
  simp only [smul_eq_mul] at h
  nlinarith only [h,cross G (R:=W) (S:=S)]

theorem pivot_cost {m : V → V} (bad : ¬ G.Colorable 5)
    (crit : ∀ u v, G.Adj u v → (G.deleteEdges {s(u,v)}).Colorable 5)
    (dj : Disjoint K U) (bi : Bi G K b) (cn : Conn G K) (size : 2 ≤ K.card)
    (wk : W ⊆ K) (mw : Pairing G W m)
    (cover : ∀ p ∈ K, ∀ w, G.Adj p w → w ∈ K ∨ w ∈ U ∨ w ∈ S)
    (Q : Finset V) (piv : ∀ p ∈ K, p ∉ Q → Pivot G U K p) :
    ∃ k : ℕ, 2 * edges G K K + 4*k ≤ k^2 + 4*K.card ∧
      W.card*k + 2*edges G W S ≤ 2*W.card*(S.card+1) + W.card*(K ∩ Q).card := by
  classical
  let T := tips G K \ Q
  have sub : T ⊆ K := fun _ h => ((mem_tips G).mp (mem_sdiff.mp h).1).1
  have pr : Private G K S T b := fun p hp =>
    pivot_witness bad crit dj bi (mem_sdiff.mp hp).1 (piv p (sub hp) (mem_sdiff.mp hp).2)
      (cover p (sub hp))
  have card : (tips G K).card ≤ T.card + (K ∩ Q).card := by
    apply le_trans _ (card_union_le T (K ∩ Q))
    apply card_le_card
    intro p hp
    by_cases h : p ∈ Q
    · exact mem_union_right _ (mem_inter.mpr ⟨((mem_tips G).mp hp).1,h⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  refine ⟨_,(tip_estimate G K size cn bi).2,?_⟩
  have := Nat.mul_le_mul_left W.card card
  rw [mul_add] at this
  have := matched_holes bi sub pr wk mw
  omega

end Shore

namespace Shore
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {U K S W : Finset V} {x p : V} {m : V → V}

/-- Large pairwise degree sums in the matched set imply the required common edge. -/
theorem degree_pivot (mat : Pairing G U m) (xu : x ∈ U) (all : ∀ q ∈ K, G.Adj q x)
    (anc : ∃ a b, a ≠ p ∧ b ≠ p ∧ G.Adj a b ∧ ∀ u ∈ U, G.Adj u a ∧ G.Adj u b)
    (hi : ∀ q ∈ K.erase p, 3 * U.card + 2 <
      2 * ((nbr G U p).card + (nbr G U q).card)) :
    Pivot G U K p := by
  obtain ⟨a,b,ap,bp,e,h⟩ := anc
  refine ⟨x,xu,all,a,b,ap,bp,e,h,?_⟩
  intro q hq
  let C := nbr G U p ∩ nbr G U q
  have lab (v) (hv : v ∈ C.erase x) : v ∈ U.erase x ∧ G.Adj p v ∧ G.Adj q v := by
    obtain ⟨ne,sub⟩ := mem_erase.mp hv
    obtain ⟨vp,vq⟩ := mem_inter.mp sub
    obtain ⟨vu,pv⟩ := mem_filter.mp vp
    exact ⟨mem_erase.mpr ⟨ne,vu⟩,pv,(mem_filter.mp vq).2⟩
  by_contra! no
  have sub : C.erase x ⊆ U := fun _ h => mem_of_mem_erase (lab _ h).1
  have cap := mat.cap sub (by
    intro v hv w hw adj
    obtain ⟨v',pv,qv⟩ := lab v hv
    obtain ⟨w',pw,qw⟩ := lab w hw
    exact no _ v' _ w' adj pv pw qv qw)
  have size := card_union_add_card_inter (nbr G U p) (nbr G U q)
  have ub := card_le_card (union_subset (filter_subset (G.Adj p) U) (filter_subset (G.Adj q) U))
  change (nbr G U p ∪ nbr G U q).card ≤ U.card at ub
  have small : C.card ≤ (C.erase x).card + 1 := by
    by_cases h : x ∈ C
    · exact (card_erase_add_one h).symm.le
    rw [erase_eq_of_notMem h]
    omega
  have := hi q hq
  unfold C at *
  omega

end Shore
