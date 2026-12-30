/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.PanStatements
@[expose] public section

/-! Lane E, layer 7 (`WeightLayer`), part 1: a test over the integers for the weights of the force on an interval of phases `x = (p+t)/q`,
`|t| ≤ R`. Everything is a polynomial in `t`; the velocity in a cell is bounded without the nodes, the mass by its 48 summands. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace PanPlan.Weight
open Wits.Gaussian.V14

abbrev S : ℤ := 1000000000000000
def addL : List ℤ → List ℤ → List ℤ
  | [],b => b
  | a::l,[] => a::l
  | a::l,b::m => (a+b)::addL l m
def smul (c : ℤ) (l : List ℤ) : List ℤ := l.map (c*·)
/-- `2 (p+t) u - q² v` -/
def step (p q : ℤ) (u v : List ℤ) : List ℤ := addL (addL (smul (2*p) u) (0::smul 2 u)) (smul (-(q*q)) v)
/-- the pairs `q^20 T_k`, `q^20 T_k'` as polynomials in `t`, `k` from the current index to 20 -/
def tabs (p q : ℤ) : ℕ → List ℤ → List ℤ → List ℤ → List ℤ → List (List ℤ × List ℤ)
  | 0,_,_,_,_ => []
  | n+1,u,u',w,w' => (smul (q^n) u,smul (q^n) w)::tabs p q n u' (step p q u' u) w' (addL (step p q w' w) (smul (2*q) u'))
def table (p q : ℤ) : List (List ℤ × List ℤ) := tabs p q 21 [1] [p,1] [] [q]
def comb : List ℤ → List (List ℤ) → List ℤ
  | a::l,u::T => addL (smul a u) (comb l T)
  | _,_ => []
def rad (R : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::l => |a|+R*rad R l
/-- centre and radius in units of `1/S` of the polynomial times `N/M` -/
def app (R N M : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0,0)
  | a::l => (a*N*S/M,R*rad R l*N*S/M+2)
def lo (a : ℤ × ℤ) : ℤ := a.1-a.2
def hi (a : ℤ × ℤ) : ℤ := a.1+a.2
def mag (a : ℤ × ℤ) : ℤ := |a.1|+a.2
def sumD : List (ℤ × ℤ) → ℤ
  | [] => 0
  | a::l => mag a+sumD l
def sumE : ℤ → List (ℤ × ℤ) → ℤ
  | _,[] => 0
  | k,a::l => k*k*mag a+sumE (k+1) l
/-- bound for the velocity in a cell -/
def ellB (w v₀ v₁ : ℤ × ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ) → ℤ
  | d₀::d₁::d,_::e₁::e =>
    let ap := 2*max (hi v₀) (hi v₁)*S/lo w+1
    let am := 2*min (lo v₀) (lo v₁)*S/hi w
    if 0 ≤ lo e₁ ∧ 0 ≤ am ∧ 0 ≤ max (hi v₀) (hi v₁) ∧ ap*hi e₁ ≤ lo d₀*S then hi d₀-am*lo e₁/S+mag d₁+sumD d+ap*sumE 2 e/S+1 else 1650000000000000
  | _,_ => 1650000000000000
/-- lower bound for `S exp (u/S)` by twelve terms -/
def series (u : ℤ) : ℕ → ℤ → ℤ → ℤ → ℤ
  | 0,_,_,a => a
  | n+1,k,t,a => let s := t*u/(k*S); series u n (k+1) s (a+s)
def expl (u : ℤ) : ℤ :=
  let a := series (u/16) 12 1 S S
  let a := a*a/S
  let a := a*a/S
  let a := a*a/S
  a*a/S
/-- nodes (rounded down) and weights (rounded up) of the rule -/
def rl : List (ℤ × ℤ) := [(-998771007252427,3153346052306),(-993530172266351,7327553901277),(-984124583722827,11477234579235),(-970591592546248,15579315722944),(-952987703160431,19616160457356),(-931386690706555,23570760839325),(-905879136715570,27426509708357),(-876572020274248,31167227832799),(-843588261624394,34777222564771),(-807066204029443,38241351065831),(-767159032515741,41545082943465),(-724034130923815,44674560856695),(-677872379632664,47616658492491),(-628867396776514,50359035553855),(-577224726083973,52890189485194),(-523160974722234,55199503699985),(-466902904750959,57277292100404),(-408686481990717,59114839698396),(-348755886292161,60704439165894),(-287362487355456,62039423159893),(-224763790394690,63114192286255),(-161222356068892,63924238584649),(-97004699209463,64466164435951),(-32380170962870,64737696812684),(32380170962869,64737696812684),(97004699209462,64466164435951),(161222356068891,63924238584649),(224763790394689,63114192286255),(287362487355455,62039423159893),(348755886292160,60704439165894),(408686481990716,59114839698396),(466902904750958,57277292100404),(523160974722233,55199503699985),(577224726083972,52890189485194),(628867396776513,50359035553855),(677872379632663,47616658492491),(724034130923814,44674560856695),(767159032515740,41545082943465),(807066204029442,38241351065831),(843588261624393,34777222564771),(876572020274247,31167227832799),(905879136715569,27426509708357),(931386690706554,23570760839325),(952987703160430,19616160457356),(970591592546247,15579315722944),(984124583722826,11477234579235),(993530172266350,7327553901277),(998771007252426,3153346052306)]
def place (z c₀ c₁ : ℤ) : ℤ := ((S-z)*c₀+(S+z)*c₁)/(2*S)
def massB (c₀ c₁ : ℤ × ℤ) (g : ℤ) : List (ℤ × ℤ) → ℤ
  | [] => 0
  | (z,co)::l => let y := max 0 (|place z c₀.1 c₁.1|-g); co*S/expl (y*y/(50*S))+1+massB c₀ c₁ g l
def KAP : ℤ := 398942280401434
def cellT (T : List (List ℤ × List ℤ)) (q R dn dd : ℤ) (c e : List ℤ) (P : List (List ℤ)) (tw : ℤ) : Bool :=
  let U := T.map Prod.fst
  let V := T.map Prod.snd
  let Z := 800000000000000000000*q^20
  let a := comb c U
  let b := comb e U
  let c₀ := app R 1 Z a
  let c₁ := app R 1 Z b
  let w := app R 1 Z (addL b (smul (-1) a))
  let L := ellB w (app R dn (Z*dd) (comb c V)) (app R dn (Z*dd) (comb e V)) (P.map fun l => app R dn (Z*dd) (comb l V)) (P.map fun l => app R 1 Z (comb l U))
  let M := hi w*KAP*massB c₀ c₁ (max c₀.2 c₁.2+|c₁.1-c₀.1|/(2*S)+3) rl/(10*S*S)+1
  decide (0 < lo w ∧ 0 ≤ L ∧ 2*L*M ≤ tw*S)
def cutT (T : List (List ℤ × List ℤ)) (q R dn dd : ℤ) (c : List ℤ) (tu : ℤ) : Bool :=
  let Z := 800000000000000000000*q^20
  let a := app R 1 Z (comb c (T.map Prod.fst))
  let y := max 0 (|a.1|-a.2)
  decide (KAP*mag (app R dn (Z*dd) (comb c (T.map Prod.snd))) ≤ 5*expl (y*y/(50*S))*tu)
def tWa : Fin 12 → ℤ := ![10^10,10^10,9*10^11,48*10^12,46*10^13,94*10^13,472*10^12,51*10^12,10^12,10^10,10^10,10^10]
def tUa : Fin 11 → ℤ := ![10^10,10^10,35*10^10,117*10^11,651*10^11,67*10^12,122*10^11,35*10^10,10^10,10^10,10^10]
def tWw : Fin 13 → ℤ := ![10^10,10^10,10^10,9*10^11,48*10^12,46*10^13,94*10^13,46*10^13,48*10^12,9*10^11,10^10,10^10,10^10]
def tUw : Fin 12 → ℤ := ![10^10,10^10,10^10,35*10^10,117*10^11,651*10^11,651*10^11,117*10^11,35*10^10,10^10,10^10,10^10]
def arcT (p : ℤ) : Prop := (∀ i : Fin 12, cellT (table p 8000) 8000 171 200000000000000000 329462462351828166 (Outer.Arc.cuts i.castSucc) (Outer.Arc.cuts i.succ) (Outer.Arc.cells i) (tWa i) = true) ∧
  ∀ i : Fin 11, cutT (table p 8000) 8000 171 200000000000000000 329462462351828166 (Outer.Arc.cuts i.castSucc.succ) (tUa i) = true
def wideT (p : ℤ) : Prop := (∀ i : Fin 13, cellT (table p 10) 10 1 25 4 (Outer.Wide13.cuts i.castSucc) (Outer.Wide13.cuts i.succ) (Outer.Wide13.cells i) (tWw i) = true) ∧
  ∀ i : Fin 12, cutT (table p 10) 10 1 25 4 (Outer.Wide13.cuts i.castSucc.succ) (tUw i) = true
instance (p : ℤ) : Decidable (arcT p) := by unfold arcT; infer_instance
instance (p : ℤ) : Decidable (wideT p) := by unfold wideT; infer_instance
set_option maxRecDepth 100000
/-! ### The same tests with every intermediate value computed once -/
/-- `f z` with `z` brought to normal form first. -/
noncomputable abbrev fz {α : Type} (z : ℤ) (f : ℤ → α) : α :=
  Int.rec (motive := fun _ => α) (fun n => Nat.rec (motive := fun _ => α) (f (Int.ofNat 0)) (fun m _ => f (Int.ofNat (Nat.succ m))) n)
    (fun n => Nat.rec (motive := fun _ => α) (f (Int.negSucc 0)) (fun m _ => f (Int.negSucc (Nat.succ m))) n) z
theorem fz_eq {α : Type} (z : ℤ) (f : ℤ → α) : fz z f = f z := by rcases z with (_|_)|(_|_) <;> rfl
noncomputable def fL {α : Type} (l : List ℤ) : (List ℤ → α) → α :=
  List.rec (motive := fun _ => (List ℤ → α) → α) (fun f => f []) (fun a _ ih f => fz a fun a => ih fun l => f (a::l)) l
theorem fL_eq {α : Type} : ∀ (l : List ℤ) (f : List ℤ → α), fL l f = f l
  | [],_ => rfl
  | a::l,f => by
    show fz a (fun a => fL l fun l => f (a::l)) = _
    rw [fz_eq,fL_eq l]
noncomputable def fp {α : Type} (p : ℤ × ℤ) (f : ℤ × ℤ → α) : α := fz p.1 fun a => fz p.2 fun b => f (a,b)
theorem fp_eq {α : Type} (p : ℤ × ℤ) (f : ℤ × ℤ → α) : fp p f = f p := by unfold fp; rw [fz_eq,fz_eq]
noncomputable def fP {α : Type} (l : List (ℤ × ℤ)) : (List (ℤ × ℤ) → α) → α :=
  List.rec (motive := fun _ => (List (ℤ × ℤ) → α) → α) (fun f => f []) (fun a _ ih f => fp a fun a => ih fun l => f (a::l)) l
theorem fP_eq {α : Type} : ∀ (l : List (ℤ × ℤ)) (f : List (ℤ × ℤ) → α), fP l f = f l
  | [],_ => rfl
  | a::l,f => by
    show fp a (fun a => fP l fun l => f (a::l)) = _
    rw [fp_eq,fP_eq l]
noncomputable def tabF (p q : ℤ) (n : ℕ) : List ℤ → List ℤ → List ℤ → List ℤ → (List (List ℤ) → List (List ℤ) → Bool) → Bool :=
  Nat.rec (motive := fun _ => List ℤ → List ℤ → List ℤ → List ℤ → (List (List ℤ) → List (List ℤ) → Bool) → Bool) (fun _ _ _ _ k => k [] [])
    (fun n ih u u' w w' k => fL (smul (q^n) u) fun a => fL (smul (q^n) w) fun b => fL (step p q u' u) fun s =>
      fL (addL (step p q w' w) (smul (2*q) u')) fun t => ih u' s w' t fun U V => k (a::U) (b::V)) n
theorem tabF_eq (p q : ℤ) : ∀ (n : ℕ) (u u' w w' : List ℤ) (k : List (List ℤ) → List (List ℤ) → Bool),
    tabF p q n u u' w w' k = k ((tabs p q n u u' w w').map Prod.fst) ((tabs p q n u u' w w').map Prod.snd)
  | 0,_,_,_,_,_ => rfl
  | n+1,u,u',w,w',k => by
    show fL (smul (q^n) u) (fun a => fL (smul (q^n) w) fun b => fL (step p q u' u) fun s =>
      fL (addL (step p q w' w) (smul (2*q) u')) fun t => tabF p q n u' s w' t fun U V => k (a::U) (b::V)) = _
    rw [fL_eq,fL_eq,fL_eq,fL_eq,tabF_eq p q n]
    rfl

/-! ### The masses over the natural numbers -/
noncomputable abbrev fn {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f (Nat.succ n)) x
theorem fn_eq {α : Type} (x : ℕ) (f : ℕ → α) : fn x f = f x := by cases x <;> rfl
noncomputable def serN (M u : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ a => f a)
    (fun _ ih K t a => fn (Nat.div (Nat.mul t u) K) fun s => fn (Nat.add a s) fun a => fn (Nat.add K M) fun K => ih K s a) n
theorem serN_succ (M u : ℕ) (f : ℕ → ℕ) (n k t a : ℕ) : serN M u f (n+1) (k*M) t a = serN M u f n ((k+1)*M) (t*u/(k*M)) (a+t*u/(k*M)) := by
  show fn (Nat.div (Nat.mul t u) (k*M)) (fun s => fn (Nat.add a s) fun a => fn (Nat.add (k*M) M) fun K => serN M u f n K s a) = _
  rw [fn_eq,fn_eq,fn_eq,show Nat.add (k*M) M = (k+1)*M from (Nat.succ_mul k M).symm]
  rfl
theorem series_succ {T : ℤ} (hT : T = S) (u : ℤ) (n : ℕ) (k t a : ℤ) : series u (n+1) k t a = series u n (k+1) (t*u/(k*T)) (a+t*u/(k*T)) := by
  rw [hT,series]
theorem cast_step (M t u k : ℕ) : ((t*u/(k*M) : ℕ) : ℤ) = (t:ℤ)*u/((k:ℤ)*M) := by push_cast; rfl
theorem serN_eq (M u : ℕ) (hM : (M:ℤ) = S) (f : ℕ → ℕ) (F : ℤ → ℤ) (hF : ∀ a : ℕ, (f a : ℤ) = F a) (n : ℕ) :
    ∀ (k t a : ℕ), (serN M u f n (k*M) t a : ℤ) = F (series u n k t a) := by
  induction n with
  | zero => intro k t a; rw [series]; exact hF a
  | succ n ih =>
    intro k t a
    rw [serN_succ,ih,series_succ hM,Int.natCast_add a,cast_step,Int.natCast_succ]
noncomputable def sq4 (M : ℕ) (f : ℕ → ℕ) (a : ℕ) : ℕ := fn (Nat.div (Nat.mul a a) M) fun a => fn (Nat.div (Nat.mul a a) M) fun a => fn (Nat.div (Nat.mul a a) M) fun a => fn (Nat.div (Nat.mul a a) M) f
theorem sq_cast (M a : ℕ) (hM : (M:ℤ) = S) : ((Nat.div (Nat.mul a a) M : ℕ) : ℤ) = (a:ℤ)*a/S := by
  rw [← hM]; exact_mod_cast rfl
noncomputable def expN (M u : ℕ) (f : ℕ → ℕ) : ℕ := fn (Nat.div u 16) fun v => serN M v (sq4 M f) 12 M M M
theorem expN_eq (M u : ℕ) (hM : (M:ℤ) = S) (f : ℕ → ℕ) (F : ℤ → ℤ) (hF : ∀ a : ℕ, (f a : ℤ) = F a) : (expN M u f : ℤ) = F (expl u) := by
  unfold expN
  have h := serN_eq M (u/16) hM (sq4 M f) (fun a => F (let a := a*a/S; let a := a*a/S; let a := a*a/S; a*a/S)) (fun a => by
    unfold sq4
    rw [fn_eq,fn_eq,fn_eq,fn_eq,hF,sq_cast _ _ hM,sq_cast _ _ hM,sq_cast _ _ hM,sq_cast _ _ hM]) 12 1 M M
  rw [Nat.one_mul] at h
  rw [fn_eq]
  refine h.trans ?_
  unfold expl
  rw [hM]
  push_cast
  rfl
def rn : List (ℕ × ℕ) := [(1998771007252427,3153346052306),(1993530172266351,7327553901277),(1984124583722827,11477234579235),(1970591592546248,15579315722944),(1952987703160431,19616160457356),(1931386690706555,23570760839325),(1905879136715570,27426509708357),(1876572020274248,31167227832799),(1843588261624394,34777222564771),(1807066204029443,38241351065831),(1767159032515741,41545082943465),(1724034130923815,44674560856695),(1677872379632664,47616658492491),(1628867396776514,50359035553855),(1577224726083973,52890189485194),(1523160974722234,55199503699985),(1466902904750959,57277292100404),(1408686481990717,59114839698396),(1348755886292161,60704439165894),(1287362487355456,62039423159893),(1224763790394690,63114192286255),(1161222356068892,63924238584649),(1097004699209463,64466164435951),(1032380170962870,64737696812684),(967619829037131,64737696812684),(902995300790538,64466164435951),(838777643931109,63924238584649),(775236209605311,63114192286255),(712637512644545,62039423159893),(651244113707840,60704439165894),(591313518009284,59114839698396),(533097095249042,57277292100404),(476839025277767,55199503699985),(422775273916028,52890189485194),(371132603223487,50359035553855),(322127620367337,47616658492491),(275965869076186,44674560856695),(232840967484260,41545082943465),(192933795970558,38241351065831),(156411738375607,34777222564771),(123427979725753,31167227832799),(94120863284431,27426509708357),(68613309293446,23570760839325),(47012296839570,19616160457356),(29408407453753,15579315722944),(15875416277174,11477234579235),(6469827733650,7327553901277),(1228992747574,3153346052306)]
def back (p : ℕ × ℕ) : ℤ × ℤ := (S-p.1,p.2)
theorem rl_back : rl = rn.map back := by decide +kernel
noncomputable def masN (M T O W C₀ C₁ g : ℕ) (l : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun s => s) (fun x _ ih s =>
    fn (Nat.div (Nat.add (Nat.mul x.1 C₀) (Nat.mul (Nat.sub T x.1) C₁)) T) fun P =>
    fn (Nat.sub (Nat.add (Nat.sub P O) (Nat.sub O P)) g) fun y =>
    fn (Nat.div (Nat.mul y y) W) fun v => fn (expN M v fun d => Nat.succ (Nat.add s (Nat.div (Nat.mul x.2 M) d))) ih) l
theorem masN_cons (M T O W C₀ C₁ g : ℕ) (x : ℕ × ℕ) (l : List (ℕ × ℕ)) (s : ℕ) : masN M T O W C₀ C₁ g (x::l) s =
    masN M T O W C₀ C₁ g l (expN M (((x.1*C₀+(T-x.1)*C₁)/T-O+(O-(x.1*C₀+(T-x.1)*C₁)/T)-g)*((x.1*C₀+(T-x.1)*C₁)/T-O+(O-(x.1*C₀+(T-x.1)*C₁)/T)-g)/W) fun d => s+x.2*M/d+1) := by
  show fn (Nat.div (Nat.add (Nat.mul x.1 C₀) (Nat.mul (Nat.sub T x.1) C₁)) T) (fun P =>
    fn (Nat.sub (Nat.add (Nat.sub P O) (Nat.sub O P)) g) fun y =>
    fn (Nat.div (Nat.mul y y) W) fun v => fn (expN M v fun d => Nat.succ (Nat.add s (Nat.div (Nat.mul x.2 M) d))) (masN M T O W C₀ C₁ g l)) = _
  rw [fn_eq,fn_eq,fn_eq,fn_eq]
  rfl
theorem place_back {T O : ℕ} (hT : (T:ℤ) = 2*S) (h0 : 0 < T) (c₀ c₁ : ℤ) (C₀ C₁ A : ℕ) (h₀ : c₀+O = C₀) (h₁ : c₁+O = C₁) (hA : A ≤ T) :
    place (S-A) c₀ c₁ = ((A*C₀+(T-A)*C₁)/T : ℕ)-(O:ℤ) := by
  unfold place
  obtain ⟨B,hB⟩ := Nat.exists_eq_add_of_le hA
  rw [show T-A = B by omega]
  have hB' : (T:ℤ) = A+B := by exact_mod_cast hB
  have hb : (B:ℤ) = 2*S-A := by omega
  have e : ((S-(S-A))*c₀+(S+(S-A))*c₁ : ℤ) = (A*C₀+B*C₁)+(-(O:ℤ))*T := by
    rw [← h₀,← h₁,hB',show (S+(S-A):ℤ) = B by omega]; ring
  rw [e,← hT,Int.add_mul_ediv_right _ _ (by omega)]
  push_cast
  rfl
theorem clip (P O g : ℕ) : max 0 (|(P:ℤ)-O|-g) = (((P-O)+(O-P)-g : ℕ) : ℤ) := by
  rcases le_total P O with h|h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega
theorem mass_cons (c₀ c₁ : ℤ × ℤ) (g z co : ℤ) (l : List (ℤ × ℤ)) : massB c₀ c₁ g ((z,co)::l) =
    co*S/expl (max 0 (|place z c₀.1 c₁.1|-g)*max 0 (|place z c₀.1 c₁.1|-g)/(50*S))+1+massB c₀ c₁ g l := by simp only [massB]
theorem masN_eq {M T O W : ℕ} (hM : (M:ℤ) = S) (hT : (T:ℤ) = 2*S) (h0 : 0 < T) (hW : (W:ℤ) = 50*S) (c₀ c₁ : ℤ × ℤ) (C₀ C₁ g : ℕ) (h₀ : c₀.1+O = C₀) (h₁ : c₁.1+O = C₁) :
    ∀ (l : List (ℕ × ℕ)) (_ : ∀ p ∈ l, p.1 ≤ T) (s : ℕ), (masN M T O W C₀ C₁ g l s : ℤ) = s+massB c₀ c₁ g (l.map back)
  | [],_,s => (Int.add_zero _).symm
  | x::l,h,s => by
    have ih := masN_eq hM hT h0 hW c₀ c₁ C₀ C₁ g h₀ h₁ l fun p hp => h p (List.mem_cons_of_mem _ hp)
    rw [masN_cons,ih,expN_eq _ _ hM _ (fun d => s+((x.2:ℤ)*S/d+1)) (fun a => by
      rw [← hM]; push_cast; rw [Int.add_assoc])]
    rw [show (x::l).map back = ((S-x.1:ℤ),(x.2:ℤ))::l.map back from rfl,mass_cons,
      place_back hT h0 _ _ C₀ C₁ x.1 h₀ h₁ (h x List.mem_cons_self),clip,← hW]
    push_cast
    exact Int.add_assoc _ _ _
theorem rn_le : ∀ p ∈ rn, p.1 ≤ 2000000000000000 := by decide +kernel
noncomputable def massQ (c₀ c₁ : ℤ × ℤ) (g : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun C₀ => Int.rec (motive := fun _ => ℤ) (fun C₁ => Int.rec (motive := fun _ => ℤ)
    (fun g => fn C₀ fun C₀ => fn C₁ fun C₁ => fn g fun g => Int.ofNat (masN 1000000000000000 2000000000000000 10000000000000000000000000000000000000000 50000000000000000 C₀ C₁ g rn 0)) (fun _ => massB c₀ c₁ g rl) g) (fun _ => massB c₀ c₁ g rl) (c₁.1+10000000000000000000000000000000000000000)) (fun _ => massB c₀ c₁ g rl) (c₀.1+10000000000000000000000000000000000000000)
theorem massQ_eq (c₀ c₁ : ℤ × ℤ) (g : ℤ) : massQ c₀ c₁ g = massB c₀ c₁ g rl := by
  unfold massQ
  generalize h₀ : c₀.1+10000000000000000000000000000000000000000 = C₀
  generalize h₁ : c₁.1+10000000000000000000000000000000000000000 = C₁
  rcases C₀ with C₀|C₀
  · rcases C₁ with C₁|C₁
    · rcases g with g|g
      · show fn C₀ (fun C₀ => fn C₁ fun C₁ => fn g fun g => Int.ofNat (masN 1000000000000000 2000000000000000 10000000000000000000000000000000000000000 50000000000000000 C₀ C₁ g rn 0)) = _
        rw [fn_eq,fn_eq,fn_eq,rl_back]
        have := masN_eq (M := 1000000000000000) (T := 2000000000000000) (O := 10000000000000000000000000000000000000000) (W := 50000000000000000) rfl rfl (by decide) rfl c₀ c₁ C₀ C₁ g h₀ h₁ rn rn_le 0
        rw [Int.ofNat_eq_natCast,this]
        simp
      · rfl
    · rfl
  · rfl

/-! ### Polynomials packed into one integer -/
def pk (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::l => a+B*pk B l
theorem pk_add (B : ℤ) : ∀ a b, pk B (addL a b) = pk B a+pk B b
  | [],b => by show pk B b = 0+pk B b; omega
  | a::l,[] => by show pk B (a::l) = pk B (a::l)+0; omega
  | a::l,b::m => by
    show (a+b)+B*pk B (addL l m) = (a+B*pk B l)+(b+B*pk B m)
    rw [pk_add B l m]; ring
theorem pk_smul (B c : ℤ) : ∀ a, pk B (smul c a) = c*pk B a
  | [] => (mul_zero c).symm
  | a::l => by
    show c*a+B*pk B (smul c l) = c*(a+B*pk B l)
    rw [pk_smul B c l]; ring
/-- all coefficients at most `m`, at most `n` of them -/
def Bd (m : ℤ) (n : ℕ) (l : List ℤ) : Prop := l.length ≤ n ∧ ∀ a ∈ l, |a| ≤ m
theorem Bd.add {m m' : ℤ} {n : ℕ} (hm : 0 ≤ m) (hm' : 0 ≤ m') : ∀ {a b : List ℤ}, Bd m n a → Bd m' n b → Bd (m+m') n (addL a b) := by
  have key : ∀ a b : List ℤ, (∀ x ∈ a, |x| ≤ m) → (∀ x ∈ b, |x| ≤ m') → (∀ x ∈ addL a b, |x| ≤ m+m') ∧ (addL a b).length ≤ max a.length b.length := by
    intro a
    induction a with
    | nil => intro b _ h; exact ⟨fun x hx => (h x hx).trans (by omega),le_max_right _ _⟩
    | cons a l ih =>
      intro b h h'
      cases b with
      | nil => exact ⟨fun x hx => (h x hx).trans (by omega),le_max_left _ _⟩
      | cons b k =>
        obtain ⟨h₁,h₂⟩ := ih k (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => h' x (List.mem_cons_of_mem _ hx))
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp (show x ∈ (a+b)::addL l k from hx) with e|e
          · rw [e]; exact (abs_add_le a b).trans (add_le_add (h a List.mem_cons_self) (h' b List.mem_cons_self))
          · exact h₁ x e
        · show (addL l k).length+1 ≤ max (l.length+1) (k.length+1)
          omega
  intro a b h h'
  obtain ⟨h₁,h₂⟩ := key a b h.2 h'.2
  exact ⟨h₂.trans (max_le h.1 h'.1),h₁⟩
theorem Bd.smul {m : ℤ} {n : ℕ} (c : ℤ) {a : List ℤ} (h : Bd m n a) : Bd (|c| * m) n (smul c a) := by
  refine ⟨(List.length_map _).trans_le h.1,fun x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  show |c*y| ≤ _
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.2 y hy) (abs_nonneg c)
def sab (l : List ℤ) : ℤ := List.rec (motive := fun _ => ℤ) 0 (fun a _ s => (a.natAbs:ℤ)+s) l
theorem sab_nn : ∀ l, 0 ≤ sab l
  | [] => le_refl _
  | a::l => add_nonneg (Int.natCast_nonneg _) (sab_nn l)
theorem Bd.comb {m : ℤ} {n : ℕ} (hm : 0 ≤ m) : ∀ (l : List ℤ) (U : List (List ℤ)) (_ : ∀ u ∈ U, Bd m n u), Bd (sab l*m) n (comb l U)
  | [],_,_ => ⟨Nat.zero_le _,by intro a h; cases h⟩
  | a::l,[],_ => ⟨Nat.zero_le _,by intro a h; cases h⟩
  | a::l,u::U,h => by
    have h₁ := (h u List.mem_cons_self).smul a
    have h₂ := Bd.comb hm l U fun v hv => h v (List.mem_cons_of_mem _ hv)
    have := h₁.add (mul_nonneg (abs_nonneg a) hm) (mul_nonneg (sab_nn l) hm) h₂
    have e : sab (a::l)*m = |a| * m+sab l*m := by
      show ((a.natAbs:ℤ)+sab l)*m = _
      rw [Int.natCast_natAbs,add_mul]
    rw [e]; exact this
noncomputable def combP (l : List ℤ) : List ℤ → ℤ → ℤ :=
  List.rec (motive := fun _ => List ℤ → ℤ → ℤ) (fun _ s => s) (fun a _ ih Q s => List.rec (motive := fun _ => ℤ) s (fun q Q _ => fz (Int.add s (Int.mul a q)) (ih Q)) Q) l
theorem combP_eq (B : ℤ) : ∀ (l : List ℤ) (U : List (List ℤ)) (s : ℤ), combP l (U.map (pk B)) s = s+pk B (comb l U)
  | [],_,s => (Int.add_zero s).symm
  | a::l,[],s => (Int.add_zero s).symm
  | a::l,u::U,s => by
    show fz (s+a*pk B u) (combP l (U.map (pk B))) = s+pk B (addL (smul a u) (comb l U))
    rw [fz_eq,combP_eq B l U,pk_add,pk_smul,Int.add_assoc]
def off (B H : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => H+B*off B H n
/-- the sum of the absolute values of the digits against the powers of `R` -/
noncomputable def radN (w M H R : ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih N => Nat.add (fn (Nat.land N M) fun d => Nat.add (Nat.sub d H) (Nat.sub H d)) (Nat.mul R (fn (Nat.shiftRight N w) ih))) n
theorem digit {w M H : ℕ} (hM : M = 2^w-1) (hH : 2^w = 2*H) (a Y : ℤ) (ha : |a| < H) (N : ℕ) (hN : (N:ℤ) = a+(2^w:ℕ)*Y+H) :
    ((Nat.land N M : ℕ) : ℤ) = a+H ∧ ((Nat.shiftRight N w : ℕ) : ℤ) = Y := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
  have e₁ : Nat.land N M = N%2^w := by rw [hM]; exact Nat.and_two_pow_sub_one_eq_mod N w
  have e₂ : Nat.shiftRight N w = N/2^w := Nat.shiftRight_eq_div_pow N w
  have hp : (0:ℤ) < (2^w:ℕ) := by exact_mod_cast Nat.two_pow_pos w
  have hB : ((2^w:ℕ):ℤ) = 2*H := by exact_mod_cast hH
  have e₃ : (N:ℤ) = (a+H)+(2^w:ℕ)*Y := by rw [hN]; ring
  rw [e₁,e₂,Int.natCast_mod,Int.natCast_ediv,e₃]
  constructor
  · rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [Int.add_mul_ediv_left _ _ hp.ne',Int.ediv_eq_zero_of_lt (by omega) (by omega),Int.zero_add]
theorem dist_cast (d H : ℕ) (a : ℤ) (h : (d:ℤ) = a+H) : ((Nat.add (Nat.sub d H) (Nat.sub H d) : ℕ) : ℤ) = |a| := by
  show (((d-H)+(H-d) : ℕ) : ℤ) = _
  rcases abs_cases a with ⟨h₁,_⟩|⟨h₁,_⟩ <;> rw [h₁] <;> omega
theorem radN_eq {w M H : ℕ} (hM : M = 2^w-1) (hH : 2^w = 2*H) (h0 : 0 < H) (R : ℕ) : ∀ (n : ℕ) (l : List ℤ) (_ : l.length ≤ n) (_ : ∀ a ∈ l, |a| < H) (N : ℕ)
    (_ : (N:ℤ) = pk (2^w:ℕ) l+off (2^w:ℕ) H n), (radN w M H R n N : ℤ) = rad R l
  | 0,[],_,_,_,_ => rfl
  | 0,a::l,h,_,_,_ => absurd h (by simp)
  | n+1,l,h,hl,N,hN => by
    have key : ∃ (a : ℤ) (k : List ℤ), k.length ≤ n ∧ (∀ x ∈ k, |x| < H) ∧ |a| < H ∧ pk (2^w:ℕ) l = a+(2^w:ℕ)*pk (2^w:ℕ) k ∧ rad R l = |a|+R*rad R k := by
      cases l with
      | nil => exact ⟨0,[],Nat.zero_le _,by simp,by simpa using h0,by simp [pk],by simp [rad]⟩
      | cons a l => exact ⟨a,l,Nat.le_of_succ_le_succ h,fun x hx => hl x (List.mem_cons_of_mem _ hx),hl a List.mem_cons_self,rfl,rfl⟩
    obtain ⟨a,k,h₁,h₂,h₃,h₄,h₅⟩ := key
    obtain ⟨d₁,d₂⟩ := digit hM hH a (pk (2^w:ℕ) k+off (2^w:ℕ) H n) h₃ N (by
      rw [hN,h₄]; show a+_*_+((H:ℤ)+(2^w:ℕ)*off (2^w:ℕ) H n) = _; ring)
    show ((Nat.add (fn (Nat.land N M) fun d => Nat.add (Nat.sub d H) (Nat.sub H d)) (Nat.mul R (fn (Nat.shiftRight N w) (radN w M H R n))) : ℕ) : ℤ) = _
    rw [fn_eq,fn_eq,h₅,← dist_cast _ H a d₁,← radN_eq hM hH h0 R n k h₁ h₂ _ d₂]
    exact_mod_cast rfl
noncomputable def appP (w M H n : ℕ) (O : ℤ) (R N D X : ℤ) : ℤ × ℤ :=
  Int.rec (motive := fun _ => ℤ × ℤ) (fun Y => fn Y fun Y => (((Nat.land Y M : ℕ):ℤ)-H,(radN w M H R.toNat n (Nat.shiftRight Y w) : ℤ))) (fun _ => (0,0)) (X+O) |> fun p => (p.1*N*S/D,R*p.2*N*S/D+2)
theorem appP_eq {w M H n : ℕ} (hM : M = 2^w-1) (hH : 2^w = 2*H) (h0 : 0 < H) {O : ℤ} (hO : O = off (2^w:ℕ) H (n+1)) {R : ℤ} (hR : 0 ≤ R) (N D : ℤ) (l : List ℤ) (hl : l ≠ [])
    (h : l.length ≤ n+1) (hb : ∀ a ∈ l, |a| < H) : appP w M H n O R N D (pk (2^w:ℕ) l) = app R N D l := by
  obtain ⟨a,k,rfl⟩ := List.exists_cons_of_ne_nil hl
  have nn : ∀ (n : ℕ) (l : List ℤ), l.length ≤ n → (∀ a ∈ l, |a| < H) → 0 ≤ pk (2^w:ℕ) l+off (2^w:ℕ) H n := by
    intro n
    induction n with
    | zero => intro l h _; cases l with
      | nil => exact le_refl _
      | cons => simp at h
    | succ n ih =>
      intro l h hb
      have hB : (0:ℤ) ≤ (2^w:ℕ) := Int.natCast_nonneg _
      cases l with
      | nil =>
        have := ih [] (Nat.zero_le _) (by simp)
        show 0 ≤ 0+((H:ℤ)+(2^w:ℕ)*off (2^w:ℕ) H n)
        have t : 0 ≤ off (2^w:ℕ) H n := by simpa [pk] using this
        have := mul_nonneg hB t
        omega
      | cons a l =>
        have t := ih l (Nat.le_of_succ_le_succ h) fun x hx => hb x (List.mem_cons_of_mem _ hx)
        have u := (abs_lt.mp (hb a List.mem_cons_self)).1
        have v := mul_nonneg hB t
        show 0 ≤ (a+(2^w:ℕ)*pk (2^w:ℕ) l)+((H:ℤ)+(2^w:ℕ)*off (2^w:ℕ) H n)
        rw [mul_add] at v
        omega
  obtain ⟨Y,hY⟩ := Int.eq_ofNat_of_zero_le (nn (n+1) (a::k) h hb)
  obtain ⟨d₁,d₂⟩ := digit hM hH a (pk (2^w:ℕ) k+off (2^w:ℕ) H n) (hb a List.mem_cons_self) Y (by
    rw [← hY]; show (a+_*_)+((H:ℤ)+(2^w:ℕ)*off (2^w:ℕ) H n) = _; ring)
  have r := radN_eq hM hH h0 R.toNat n k (Nat.le_of_succ_le_succ h) (fun x hx => hb x (List.mem_cons_of_mem _ hx)) _ d₂
  rw [Int.toNat_of_nonneg hR] at r
  unfold appP
  rw [hO,hY]
  show ((fn Y fun Y => (((Nat.land Y M : ℕ):ℤ)-H,(radN w M H R.toNat n (Nat.shiftRight Y w) : ℤ))).1*N*S/D,
    R*(fn Y fun Y => (((Nat.land Y M : ℕ):ℤ)-H,(radN w M H R.toNat n (Nat.shiftRight Y w) : ℤ))).2*N*S/D+2) = _
  rw [fn_eq,r]
  show ((((Nat.land Y M : ℕ):ℤ)-H)*N*S/D,_) = _
  rw [d₁,Int.add_sub_cancel]
  rfl
/-- the shape of a table: enough polynomials, the second one nonempty -/
def two : List (List ℤ) → Bool
  | _::(_::_)::_ => true
  | _ => false
def two' : List ℤ → Bool
  | _::_::_ => true
  | _ => false
theorem comb_ne : ∀ {l : List ℤ} {U : List (List ℤ)}, two' l = true → two U = true → comb l U ≠ []
  | a::b::l,u::(v::vs)::U,_,_ => by
    have h : ∀ (x : List ℤ) (y : ℤ) (z k : List ℤ), addL x (addL (y::z) k) ≠ [] := by
      intro x y z k
      cases x <;> cases k <;> simp [addL]
    exact h (smul a u) (b*v) (smul b vs) (comb l U)
  | [],_,h,_ => by cases h
  | [_],_,h,_ => by cases h
  | _::_::_,[],_,h => by cases h
  | _::_::_,[_],_,h => by cases h
  | _::_::_,_::[]::_,_,h => by cases h
def Good (m : ℤ) (U : List (List ℤ)) : Prop := two U = true ∧ ∀ u ∈ U, Bd m 21 u
instance (m : ℤ) (n : ℕ) (l : List ℤ) : Decidable (Bd m n l) := by unfold Bd; infer_instance
instance (m : ℤ) (U : List (List ℤ)) : Decidable (Good m U) := by unfold Good; infer_instance
def MM : ℕ := 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493376
def HH : ℕ := 6703903964971298549787012499102923063739682910296196688861780721860882015036773488400937149083451713845015929093243025426876941405973284973216824503042048
def OFF : ℤ := 236310698260438637134164877528647205299400179062300389222678372875509360188553173576573685538790973536891157988605045693863731597696949604260711298281416861317246541581865310717289641850050799060601382271267885345965147227215935293851762879346226456224309984047975145146043839411120769095151459226720390229941671965643407101915270812271647530040041610253736537555825621767887414726574238023556894988704727406060469442313771911299796730313956472216304310142836178444311817571442543585665176954465134966017187963933491897083262138255933004820161123451970045556457111710525401358907837350395120272307438633893435198268379902889401505690829975450170870013428888654054154880714047916874417017051305470974264252275665874683616405301089953494446778950995257507376086456817784200858024949341060884878972406915864206628222765416062971404272943895620772932291903873068076521158219669792090845914304994622821022428535038971398875249353497739196827279798039842777491632938867512626422680232977291121480634077830103242001835276097865740759258906646486051383192131640452172408969064434273001600986959249759777889054395231493471104617154946803950106822847645293738658681908321732823506212801026702278965405828017115193966210383063644575011362861700520658914003667681761578602509084197591202071396274870609663617370428612684874397824185203215034224096536160717223314985480319304327615264812579174668142455007252814935781047646688082475820083514900925054618621917865241347401101366774731972207563806442430248726508865029666372901251936980254394972868808810682630995923888235357049055602043669017304084550760052154295584466517649942234832076877112528553874449623752417972797453326833164010861209801862991082494149934605110481669265937176447943609877375037069516888042818835086940301045463513014303846139190174414286075606320971598479741699730130302877053486276173500974228223644287389464222732766377324267732711979138177435890937851799197144290583289096353183262975252521988360317188292019940435515799479354160094572137358650813259110342131792467235005973343054284220446496019926606334134257892178358759157397015295621612278144815653199075036170941882928598392000931925714137700506973167147966441040953627840349986518773796635780522336100789745076881338865710984013770203287170251547705618664749988924168423421749850689971187716622040292939185951114915611497309083855387557404122684348308802648683963086900239930839297008765654536627070110854872384587298907703807332560489603381115239378408731545324718483486231049208068933945667841322023461593380748474707492631949655612593624012610244117329819382729994137625759135575319224449689322184811461638223028833349041987350648242310404124250518814608167562712330101375251994034926642198092809119965637286401058190043007796631521771428102519716024546372008924915650381998046578171218938878125281260766819437911233195680596214123392113866018343286657663094569039354586952289563534425313072582871005025982981502494613620735710208821983203200606641266100593617303681305960766833661334795752142061566193225751883869958952668659314277838184601304663365206376009494336023577060348909287981382366290624416224183216606669278368618113099875040562160100225797452205828766684547585866489554270154235680116823902506721476608
def okl (l : List ℤ) : Bool := two' l && decide (sab l < 649037107316853453566312041152512)
/-- `app` of a combination, through the packed table -/
noncomputable def appC (U : List (List ℤ)) (Q : List ℤ) (R N D : ℤ) (l : List ℤ) : ℤ × ℤ :=
  cond (okl l) (appP 512 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084095 HH 20 OFF R N D (combP l Q 0)) (app R N D (comb l U))
noncomputable def appW (U : List (List ℤ)) (Q : List ℤ) (R N D : ℤ) (c e : List ℤ) : ℤ × ℤ :=
  cond (okl c && okl e) (appP 512 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084095 HH 20 OFF R N D (Int.add (combP e Q 0) (Int.mul (-1) (combP c Q 0)))) (app R N D (addL (comb e U) (smul (-1) (comb c U))))
theorem fM : 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084095 = 2^512-1 := by decide +kernel
theorem fH : 2^512 = 2*HH := by decide +kernel
theorem fO : OFF = off (2^512:ℕ) HH 21 := by decide +kernel
theorem fB : 649037107316853453566312041152512*(MM:ℤ)+649037107316853453566312041152512*(MM:ℤ) < (HH:ℕ) := by decide +kernel
theorem f0 : 0 < HH := by decide +kernel
theorem fMM : 0 < (MM:ℤ) := by decide +kernel
theorem okl_ok {l : List ℤ} (h : okl l = true) : two' l = true ∧ sab l < 649037107316853453566312041152512 := by
  unfold okl at h
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨a,of_decide_eq_true b⟩
theorem appC_eq {U : List (List ℤ)} (hU : Good MM U) {R : ℤ} (hR : 0 ≤ R) (N D : ℤ) (l : List ℤ) : appC U (U.map (pk (2^512:ℕ))) R N D l = app R N D (comb l U) := by
  unfold appC
  cases h : okl l with
  | false => rfl
  | true =>
    obtain ⟨h₁,h₂⟩ := okl_ok h
    have b := Bd.comb fMM.le l U hU.2
    show appP _ _ _ _ _ _ _ _ _ = _
    rw [combP_eq,Int.zero_add]
    refine appP_eq fM fH f0 fO hR N D _ (comb_ne h₁ hU.1) b.1 fun a ha => ?_
    have := mul_lt_mul_of_pos_right h₂ fMM
    exact ((b.2 a ha).trans_lt this).trans ((lt_add_of_pos_left _ (mul_pos (by norm_num) fMM)).trans fB)
theorem addL_ne {a b : List ℤ} (h : a ≠ []) : addL a b ≠ [] := by
  cases a <;> cases b <;> simp_all [addL]
theorem appW_eq {U : List (List ℤ)} (hU : Good MM U) {R : ℤ} (hR : 0 ≤ R) (N D : ℤ) (c e : List ℤ) :
    appW U (U.map (pk (2^512:ℕ))) R N D c e = app R N D (addL (comb e U) (smul (-1) (comb c U))) := by
  unfold appW
  cases h : okl c && okl e with
  | false => rfl
  | true =>
    obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨c₁,c₂⟩ := okl_ok h₁
    obtain ⟨e₁,e₂⟩ := okl_ok h₂
    have bc := (Bd.comb fMM.le c U hU.2).smul (-1)
    have be := Bd.comb fMM.le e U hU.2
    rw [show |(-1:ℤ)| = 1 from rfl,one_mul] at bc
    have b := be.add (mul_nonneg (sab_nn e) fMM.le) (mul_nonneg (sab_nn c) fMM.le) bc
    show appP _ _ _ _ _ _ _ _ _ = _
    rw [combP_eq,combP_eq,Int.zero_add,Int.zero_add,show Int.add (pk (2^512:ℕ) (comb e U)) (Int.mul (-1) (pk (2^512:ℕ) (comb c U))) = pk (2^512:ℕ) (addL (comb e U) (smul (-1) (comb c U))) from by
      rw [pk_add,pk_smul]; rfl]
    refine appP_eq fM fH f0 fO hR N D _ (addL_ne (comb_ne e₁ hU.1)) b.1 fun a ha => ?_
    have h₃ := mul_lt_mul_of_pos_right e₂ fMM
    have h₄ := mul_lt_mul_of_pos_right c₂ fMM
    exact ((b.2 a ha).trans_lt (add_lt_add h₃ h₄)).trans fB

noncomputable def pkF (l : List ℤ) : ℤ := List.rec (motive := fun _ => ℤ) 0 (fun a _ s => Int.add a (Int.mul (Int.ofNat 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096) s)) l
theorem pkF_eq : ∀ l, pkF l = pk (2^512:ℕ) l
  | [] => rfl
  | a::l => by
    show a+(((13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096:ℕ):ℤ))*pkF l = a+(2^512:ℕ)*pk (2^512:ℕ) l
    rw [pkF_eq l,show (13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084096:ℕ) = 2^512 by decide +kernel]
def gd (U : List (List ℤ)) : Bool := two U && U.all fun u => Nat.ble u.length 21 && u.all fun a => Nat.ble a.natAbs MM
theorem and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := (Bool.and_eq_true _ _).mp h
theorem gd_ok {U : List (List ℤ)} (h : gd U = true) : Good MM U := by
  obtain ⟨h₁,h₂⟩ := and_split h
  refine ⟨h₁,fun u hu => ?_⟩
  obtain ⟨h₃,h₄⟩ := and_split (List.all_eq_true.mp h₂ u hu)
  refine ⟨Nat.le_of_ble_eq_true h₃,fun a ha => ?_⟩
  have := Nat.le_of_ble_eq_true (List.all_eq_true.mp h₄ a ha)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this
noncomputable def cellF (U V : List (List ℤ)) (A B : List ℤ) (q R dn dd : ℤ) (c e : List ℤ) (P : List (List ℤ)) (tw : ℤ) : Bool :=
  fz (800000000000000000000*q^20) fun Z => fz (Z*dd) fun Y =>
  fp (appC U A R 1 Z c) fun c₀ => fp (appC U A R 1 Z e) fun c₁ => fp (appW U A R 1 Z c e) fun w =>
  fp (appC V B R dn Y c) fun v₀ => fp (appC V B R dn Y e) fun v₁ =>
  fP (P.map fun l => appC V B R dn Y l) fun d => fP (P.map fun l => appC U A R 1 Z l) fun f =>
  fz (ellB w v₀ v₁ d f) fun L => fz (max c₀.2 c₁.2+|c₁.1-c₀.1|/(2*S)+3) fun g => fz (massQ c₀ c₁ g) fun m =>
  fz (hi w*KAP*m/(10*S*S)+1) fun M => decide (0 < lo w ∧ 0 ≤ L ∧ 2*L*M ≤ tw*S)
theorem cellF_eq (T : List (List ℤ × List ℤ)) (hU : Good MM (T.map Prod.fst)) (hV : Good MM (T.map Prod.snd)) (q : ℤ) {R : ℤ} (hR : 0 ≤ R) (dn dd : ℤ) (c e : List ℤ) (P : List (List ℤ)) (tw : ℤ) :
    cellF (T.map Prod.fst) (T.map Prod.snd) ((T.map Prod.fst).map (pk (2^512:ℕ))) ((T.map Prod.snd).map (pk (2^512:ℕ))) q R dn dd c e P tw = cellT T q R dn dd c e P tw := by
  unfold cellF cellT
  simp only [fz_eq,fp_eq,fP_eq,massQ_eq,appC_eq hU hR,appC_eq hV hR,appW_eq hU hR]
noncomputable def expQ (v : ℤ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun v => Int.ofNat (fn v fun v => expN 1000000000000000 v fun x => x)) (fun _ => expl v) v
theorem expQ_eq (v : ℤ) : expQ v = expl v := by
  cases v with
  | ofNat v =>
    show ((fn v fun v => expN 1000000000000000 v fun x => x : ℕ) : ℤ) = _
    rw [fn_eq]; exact expN_eq 1000000000000000 v rfl _ (fun a => a) fun _ => rfl
  | negSucc v => rfl
noncomputable def cutF (U V : List (List ℤ)) (A B : List ℤ) (q R dn dd : ℤ) (c : List ℤ) (tu : ℤ) : Bool :=
  fz (800000000000000000000*q^20) fun Z => fp (appC U A R 1 Z c) fun a => fz (max 0 (|a.1|-a.2)) fun y => fz (y*y/(50*S)) fun v =>
  fp (appC V B R dn (Z*dd) c) fun d => fz (expQ v) fun x => decide (KAP*mag d ≤ 5*x*tu)
theorem cutF_eq (T : List (List ℤ × List ℤ)) (hU : Good MM (T.map Prod.fst)) (hV : Good MM (T.map Prod.snd)) (q : ℤ) {R : ℤ} (hR : 0 ≤ R) (dn dd : ℤ) (c : List ℤ) (tu : ℤ) :
    cutF (T.map Prod.fst) (T.map Prod.snd) ((T.map Prod.fst).map (pk (2^512:ℕ))) ((T.map Prod.snd).map (pk (2^512:ℕ))) q R dn dd c tu = cutT T q R dn dd c tu := by
  unfold cutF cutT
  simp only [fz_eq,fp_eq,expQ_eq,appC_eq hU hR,appC_eq hV hR]
/-- the table, its packed form and the bounds of its coefficients -/
noncomputable def tabK (p q : ℤ) (k : List (List ℤ) → List (List ℤ) → List ℤ → List ℤ → Bool) : Bool :=
  tabF p q 21 [1] [p,1] [] [q] fun U V => gd U && (gd V && fL (U.map pkF) fun A => fL (V.map pkF) fun B => k U V A B)
theorem tabK_ok {p q : ℤ} {k : List (List ℤ) → List (List ℤ) → List ℤ → List ℤ → Bool} (h : tabK p q k = true) :
    Good MM ((table p q).map Prod.fst) ∧ Good MM ((table p q).map Prod.snd) ∧
      k ((table p q).map Prod.fst) ((table p q).map Prod.snd) (((table p q).map Prod.fst).map (pk (2^512:ℕ))) (((table p q).map Prod.snd).map (pk (2^512:ℕ))) = true := by
  unfold tabK at h
  rw [tabF_eq] at h
  obtain ⟨h₁,h₂⟩ := and_split h
  obtain ⟨h₂,h₃⟩ := and_split h₂
  rw [fL_eq,fL_eq,show pkF = pk (2^512:ℕ) from funext pkF_eq] at h₃
  exact ⟨gd_ok h₁,gd_ok h₂,h₃⟩
noncomputable def arcF (p : ℤ) : Bool := tabK p 8000 fun U V A B =>
  decide (∀ i : Fin 12, cellF U V A B 8000 171 200000000000000000 329462462351828166 (Outer.Arc.cuts i.castSucc) (Outer.Arc.cuts i.succ) (Outer.Arc.cells i) (tWa i) = true) &&
  decide (∀ i : Fin 11, cutF U V A B 8000 171 200000000000000000 329462462351828166 (Outer.Arc.cuts i.castSucc.succ) (tUa i) = true)
noncomputable def wideF (p : ℤ) : Bool := tabK p 10 fun U V A B =>
  decide (∀ i : Fin 13, cellF U V A B 10 1 25 4 (Outer.Wide13.cuts i.castSucc) (Outer.Wide13.cuts i.succ) (Outer.Wide13.cells i) (tWw i) = true) &&
  decide (∀ i : Fin 12, cutF U V A B 10 1 25 4 (Outer.Wide13.cuts i.castSucc.succ) (tUw i) = true)
theorem arcF_ok {p : ℤ} (h : arcF p = true) : arcT p := by
  obtain ⟨hU,hV,h⟩ := tabK_ok h
  obtain ⟨h₁,h₂⟩ := and_split h
  exact ⟨fun i => (cellF_eq _ hU hV _ (by decide) _ _ _ _ _ _).symm.trans (of_decide_eq_true h₁ i),fun i => (cutF_eq _ hU hV _ (by decide) _ _ _ _).symm.trans (of_decide_eq_true h₂ i)⟩
theorem wideF_ok {p : ℤ} (h : wideF p = true) : wideT p := by
  obtain ⟨hU,hV,h⟩ := tabK_ok h
  obtain ⟨h₁,h₂⟩ := and_split h
  exact ⟨fun i => (cellF_eq _ hU hV _ (by decide) _ _ _ _ _ _).symm.trans (of_decide_eq_true h₁ i),fun i => (cutF_eq _ hU hV _ (by decide) _ _ _ _).symm.trans (of_decide_eq_true h₂ i)⟩
theorem arc₀ : arcT 7203 := arcF_ok (by decide +kernel)
theorem arc₁ : arcT 7545 := arcF_ok (by decide +kernel)
theorem arc₂ : arcT 7887 := arcF_ok (by decide +kernel)
theorem arc₃ : arcT 8229 := arcF_ok (by decide +kernel)
theorem wide₀ : wideT (-1) := wideF_ok (by decide +kernel)
theorem wide₁ : wideT 1 := wideF_ok (by decide +kernel)
end PanPlan.Weight
