/- Part of the Lean 4.36 version of the v14 development. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.CP56WideFields
@[expose] public section

/-! The seeds of a packed row. The argument of each exponential is below `2^-23`, so the first sixty-one stages of the series only
change the later ones by less than three units; one remainder shows that this does not change the value. -/
set_option autoImplicit false
set_option exponentiation.threshold 3200
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false
namespace Wits.Gaussian.V14.Phase.SeedFast
open WideHorner
universe u
noncomputable def seqN {β : Sort u} (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive := fun _ => β) (k (nat_lit 0)) (fun m _ => k (Nat.succ m)) n
theorem seqN_eq {β : Sort u} (n : ℕ) (k : ℕ → β) : seqN n k = k n := by cases n <;> rfl
noncomputable def gd (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
theorem gd_iff (a b : Bool) : gd a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide
def D : ℕ := (nat_lit 2772669694120814859578414184143083703436437075375816575170479580614621307805625623039974406104139578097391210961403571828974157824)
theorem D_eq : unit430 = D := by decide +kernel
def st (n x s : ℕ) : ℕ := (D*(n*D)-x*s)/(n*D)
def run (x : ℕ) : ℕ → ℕ
  | 0 => D
  | j+1 => st (21-j) x (run x j)
theorem expand_succ (x k : ℕ) : expand x (k+1) = st (82-k) x (expand x k) := by
  have h : expand x (k+1) = (unit430*((82-k)*unit430)-x*expand x k)/((82-k)*unit430) := rfl
  rw [h,D_eq]; rfl
def Near (a b δ : ℕ) : Prop := a ≤ b+δ ∧ b ≤ a+δ
theorem div_near {t a b e : ℕ} (ht : 0 < t) (h : a ≤ b+e) : a/t ≤ b/t+(e/t+1) := by
  have h1 := Nat.div_add_mod b t
  have h2 := Nat.div_add_mod e t
  have h3 := Nat.mod_lt b ht
  have h4 := Nat.mod_lt e ht
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul ht]
  have e1 : (b/t+(e/t+1)).succ*t = t*(b/t)+t*(e/t)+t+t := by rw [Nat.succ_eq_add_one]; ring
  rw [e1]; omega
theorem st_one {n x X s r δ : ℕ} (hn : 0 < n) (hx : x ≤ X) (h : r ≤ s+δ) : st n x s ≤ st n x r+(X*δ/D+1) := by
  have hD : 0 < D := by decide +kernel
  have h1 : x*r ≤ x*s+x*δ := (Nat.mul_le_mul_left x h).trans (le_of_eq (Nat.mul_add _ _ _))
  have h2 : D*(n*D)-x*s ≤ D*(n*D)-x*r+x*δ := by omega
  refine (div_near (Nat.mul_pos hn hD) h2).trans (Nat.add_le_add_left (Nat.add_le_add_right ?_ 1) _)
  exact (Nat.div_le_div_right (Nat.mul_le_mul_right δ hx)).trans (Nat.div_le_div_left (Nat.le_mul_of_pos_left D hn) hD)
def dl : ℕ → ℕ
  | 0 => D
  | j+1 => 2^407*dl j/D+1
theorem run_near {x : ℕ} (hx : x ≤ 2^407) (j : ℕ) (hj : j ≤ 19) : Near (run x j) (expand x (61+j)) (dl j) := by
  induction j with
  | zero =>
    have h := (stage_agrees x (hx.trans (by decide +kernel)) 61 (by decide)).2
    rw [D_eq] at h
    exact ⟨Nat.le_add_left _ _,h.trans (Nat.le_add_right _ _)⟩
  | succ j ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    rw [show 61+(j+1) = (61+j)+1 from rfl,expand_succ,show 82-(61+j) = 21-j by omega]
    exact ⟨st_one (by omega) hx h2,st_one (by omega) hx h1⟩
theorem dl_last : dl 19 ≤ 2 := by decide +kernel
def early (x : ℕ) : ℕ := Nat.div (Nat.sub (nat_lit 23063091698088039106471396440604437077949725471384074864674506928422804160366279806814444130038778001966757946935415181166129225726880491300131207905197788651642041106199252717578122290859454706646977847043796867546102801545271143790380893861600044030181244928) (Nat.mul x (Nat.div (Nat.sub (nat_lit 30750788930784052141961861920805916103932967295178766486232675904563738880488373075752592173385037335955677262580553574888172300969173988400174943873597051535522721474932336956770829721145939608862637129391729156728137068727028191720507858482133392040241659904) (Nat.mul x (Nat.div (Nat.sub (nat_lit 38438486163480065177452327401007395129916209118973458107790844880704673600610466344690740216731296669944596578225691968610215376211467485500218679841996314419403401843665421195963537151432424511078296411739661445910171335908785239650634823102666740050302074880) (Nat.mul x (Nat.div (Nat.sub (nat_lit 46126183396176078212942792881208874155899450942768149729349013856845608320732559613628888260077556003933515893870830362332258451453760982600262415810395577303284082212398505435156244581718909413293955694087593735092205603090542287580761787723200088060362489856) (Nat.mul x (Nat.div (Nat.sub (nat_lit 53813880628872091248433258361410353181882692766562841350907182832986543040854652882567036303423815337922435209515968756054301526696054479700306151778794840187164762581131589674348952012005394315509614976435526024274239870272299335510888752343733436070422904832) (Nat.mul x (Nat.div (Nat.sub (nat_lit 61501577861568104283923723841611832207865934590357532972465351809127477760976746151505184346770074671911354525161107149776344601938347976800349887747194103071045442949864673913541659442291879217725274258783458313456274137454056383441015716964266784080483319808) (Nat.mul x (Nat.div (Nat.sub (nat_lit 69189275094264117319414189321813311233849176414152224594023520785268412481098839420443332390116334005900273840806245543498387677180641473900393623715593365954926123318597758152734366872578364119940933541131390602638308404635813431371142681584800132090543734784) (Nat.mul x (Nat.div (Nat.sub (nat_lit 76876972326960130354904654802014790259832418237946916215581689761409347201220932689381480433462593339889193156451383937220430752422934971000437359683992628838806803687330842391927074302864849022156592823479322891820342671817570479301269646205333480100604149760) (Nat.mul x (Nat.div (Nat.sub (nat_lit 84564669559656143390395120282216269285815660061741607837139858737550281921343025958319628476808852673878112472096522330942473827665228468100481095652391891722687484056063926631119781733151333924372252105827255181002376938999327527231396610825866828110664564736) (Nat.mul x (Nat.div (Nat.sub (nat_lit 92252366792352156425885585762417748311798901885536299458698027713691216641465119227257776520155112007867031787741660724664516902907521965200524831620791154606568164424797010870312489163437818826587911388175187470184411206181084575161523575446400176120724979712) (Nat.mul x (Nat.div (Nat.sub (nat_lit 99940064025048169461376051242619227337782143709330991080256196689832151361587212496195924563501371341855951103386799118386559978149815462300568567589190417490448844793530095109505196593724303728803570670523119759366445473362841623091650540066933524130785394688) (Nat.mul x (Nat.div (Nat.sub (nat_lit 107627761257744182496866516722820706363765385533125682701814365665973086081709305765134072606847630675844870419031937512108603053392108959400612303557589680374329525162263179348697904024010788631019229952871052048548479740544598671021777504687466872140845809664) (Nat.mul x (Nat.div (Nat.sub (nat_lit 115315458490440195532356982203022185389748627356920374323372534642114020801831399034072220650193890009833789734677075905830646128634402456500656039525988943258210205530996263587890611454297273533234889235218984337730514007726355718951904469308000220150906224640) (Nat.mul x (Nat.div (Nat.sub (nat_lit 123003155723136208567847447683223664415731869180715065944930703618254955521953492303010368693540149343822709050322214299552689203876695953600699775494388206142090885899729347827083318884583758435450548517566916626912548274908112766882031433928533568160966639616) (Nat.mul x (Nat.div (Nat.sub (nat_lit 130690852955832221603337913163425143441715111004509757566488872594395890242075585571948516736886408677811628365967352693274732279118989450700743511462787469025971566268462432066276026314870243337666207799914848916094582542089869814812158398549066916171027054592) (Nat.mul x (Nat.div (Nat.sub (nat_lit 138378550188528234638828378643626622467698352828304449188047041570536824962197678840886664780232668011800547681612491086996775354361282947800787247431186731909852246637195516305468733745156728239881867082262781205276616809271626862742285363169600264181087469568) (Nat.mul x (Nat.div (Nat.sub (nat_lit 146066247421224247674318844123828101493681594652099140809605210546677759682319772109824812823578927345789466997257629480718818429603576444900830983399585994793732927005928600544661441175443213142097526364610713494458651076453383910672412327790133612191147884544) (Nat.mul x (Nat.div (Nat.sub (nat_lit 153753944653920260709809309604029580519664836475893832431163379522818694402441865378762960866925186679778386312902767874440861504845869942000874719367985257677613607374661684783854148605729698044313185646958645783640685343635140958602539292410666960201208299520) (Nat.mul x (Nat.div (Nat.sub (nat_lit 161441641886616273745299775084231059545648078299688524052721548498959629122563958647701108910271446013767305628547906268162904580088163439100918455336384520561494287743394769023046856036016182946528844929306578072822719610816898006532666257031200308211268714496) (Nat.mul x ((nat_lit 2772669694120814859578414184143083703436437075375816575170479580614621307805625623039974406104139578097391210961403571828974157824)))) (nat_lit 58226063576537112051146697867004757772165178582892148078580071192907047463918138083839462528186931140045215430189475008408457314304)))) (nat_lit 55453393882416297191568283682861674068728741507516331503409591612292426156112512460799488122082791561947824219228071436579483156480)))) (nat_lit 52680724188295482331989869498718590365292304432140514928239112031677804848306886837759513715978651983850433008266667864750508998656)))) (nat_lit 49908054494174667472411455314575506661855867356764698353068632451063183540501261214719539309874512405753041797305264292921534840832)))) (nat_lit 47135384800053852612833041130432422958419430281388881777898152870448562232695635591679564903770372827655650586343860721092560683008)))) (nat_lit 44362715105933037753254626946289339254982993206013065202727673289833940924890009968639590497666233249558259375382457149263586525184)))) (nat_lit 41590045411812222893676212762146255551546556130637248627557193709219319617084384345599616091562093671460868164421053577434612367360)))) (nat_lit 38817375717691408034097798578003171848110119055261432052386714128604698309278758722559641685457954093363476953459650005605638209536)))) (nat_lit 36044706023570593174519384393860088144673681979885615477216234547990077001473133099519667279353814515266085742498246433776664051712)))) (nat_lit 33272036329449778314940970209717004441237244904509798902045754967375455693667507476479692873249674937168694531536842861947689893888)))) (nat_lit 30499366635328963455362556025573920737800807829133982326875275386760834385861881853439718467145535359071303320575439290118715736064)))) (nat_lit 27726696941208148595784141841430837034364370753758165751704795806146213078056256230399744061041395780973912109614035718289741578240)))) (nat_lit 24954027247087333736205727657287753330927933678382349176534316225531591770250630607359769654937256202876520898652632146460767420416)))) (nat_lit 22181357552966518876627313473144669627491496603006532601363836644916970462445004984319795248833116624779129687691228574631793262592)))) (nat_lit 19408687858845704017048899289001585924055059527630716026193357064302349154639379361279820842728977046681738476729825002802819104768)))) (nat_lit 16636018164724889157470485104858502220618622452254899451022877483687727846833753738239846436624837468584347265768421430973844946944)))) (nat_lit 13863348470604074297892070920715418517182185376879082875852397903073106539028128115199872030520697890486956054807017859144870789120)))) (nat_lit 11090678776483259438313656736572334813745748301503266300681918322458485231222502492159897624416558312389564843845614287315896631296)))) (nat_lit 8318009082362444578735242552429251110309311226127449725511438741843863923416876869119923218312418734292173632884210715486922473472)
theorem st_lit {C T n : ℕ} (hC : Nat.beq C (Nat.mul D (Nat.mul n D)) = true) (hT : Nat.beq T (Nat.mul n D) = true) (x : ℕ) {s r : ℕ} (h : s = r) :
    Nat.div (Nat.sub C (Nat.mul x s)) T = st n x r := by
  rw [Nat.eq_of_beq_eq_true hC,Nat.eq_of_beq_eq_true hT,h]; rfl
theorem early_eq (x : ℕ) : early x = run x 19 :=
  st_lit (n:=3) (by decide +kernel) (by decide +kernel) x (st_lit (n:=4) (by decide +kernel) (by decide +kernel) x (st_lit (n:=5) (by decide +kernel) (by decide +kernel) x (st_lit (n:=6) (by decide +kernel) (by decide +kernel) x (st_lit (n:=7) (by decide +kernel) (by decide +kernel) x (st_lit (n:=8) (by decide +kernel) (by decide +kernel) x (st_lit (n:=9) (by decide +kernel) (by decide +kernel) x (st_lit (n:=10) (by decide +kernel) (by decide +kernel) x (st_lit (n:=11) (by decide +kernel) (by decide +kernel) x (st_lit (n:=12) (by decide +kernel) (by decide +kernel) x (st_lit (n:=13) (by decide +kernel) (by decide +kernel) x (st_lit (n:=14) (by decide +kernel) (by decide +kernel) x (st_lit (n:=15) (by decide +kernel) (by decide +kernel) x (st_lit (n:=16) (by decide +kernel) (by decide +kernel) x (st_lit (n:=17) (by decide +kernel) (by decide +kernel) x (st_lit (n:=18) (by decide +kernel) (by decide +kernel) x (st_lit (n:=19) (by decide +kernel) (by decide +kernel) x (st_lit (n:=20) (by decide +kernel) (by decide +kernel) x (st_lit (n:=21) (by decide +kernel) (by decide +kernel) x ((rfl : (nat_lit 2772669694120814859578414184143083703436437075375816575170479580614621307805625623039974406104139578097391210961403571828974157824) = D))))))))))))))))))))
def C2 : ℕ := (nat_lit 15375394465392026070980930960402958051966483647589383243116337952281869440244186537876296086692518667977838631290276787444086150484586994200087471936798525767761360737466168478385414860572969804431318564695864578364068534363514095860253929241066696020120829952)
def T2 : ℕ := (nat_lit 5545339388241629719156828368286167406872874150751633150340959161229242615611251246079948812208279156194782421922807143657948315648)
def C1 : ℕ := (nat_lit 7687697232696013035490465480201479025983241823794691621558168976140934720122093268938148043346259333988919315645138393722043075242293497100043735968399262883880680368733084239192707430286484902215659282347932289182034267181757047930126964620533348010060414976)
theorem cut {v w t e : ℕ} (h : Near v w e) (h1 : e ≤ v%t) (h2 : v%t+e < t) : w/t = v/t := by
  have h3 := Nat.div_add_mod v t
  obtain ⟨h4,h5⟩ := h
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; omega
  · rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm]; omega
/-- the value of the series, given to `k` -/
noncomputable def ex (x : ℕ) (k : ℕ → Bool) : Bool :=
  seqN (Nat.sub C2 (Nat.mul x (early x))) fun v => gd (Nat.ble x (nat_lit 330527984395124299475957654016385519914202341482140609642324397637202895618155672912594605219857642423795606012511679152128)) (seqN (Nat.mod v T2) fun r =>
    gd (Nat.ble (nat_lit 661055968790248598951915308032771039828404682964281219284648795274405791236311345825189210439715284847591212025023358304256) r) (gd (Nat.ble (Nat.add r (nat_lit 661055968790248598951915308032771039828404682964281219284648795274405791236311345825189210439715284847591212025023358304257)) T2) (k (Nat.div (Nat.sub C1 (Nat.mul x (Nat.div v T2))) D))))
theorem lt_of_add {r z t : ℕ} (h : Nat.add r (z+1) ≤ t) : r+z < t := h
theorem ex_ok {x : ℕ} {k : ℕ → Bool} (h : ex x k = true) : x ≤ 2^407 ∧ k (expand x 82) = true := by
  unfold ex at h
  rw [seqN_eq,gd_iff,seqN_eq,gd_iff,gd_iff] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hx : x ≤ 2^407 := (Nat.le_of_ble_eq_true h1).trans (le_of_eq (by decide +kernel))
  have n0 := run_near hx 19 (le_refl _)
  have n1 : Near (Nat.sub C2 (Nat.mul x (early x))) (C2-x*expand x 80) (2^408) := by
    rw [early_eq]
    change Near (C2-x*run x 19) _ _
    have q (a b : ℕ) (hq : a ≤ b+dl 19) : x*a ≤ x*b+2^408 := by
      have q1 := Nat.mul_le_mul_left x (hq.trans (Nat.add_le_add_left dl_last b))
      have q2 : x*2 ≤ 2^408 := (Nat.mul_le_mul_right 2 hx).trans (le_of_eq (by decide +kernel))
      rw [Nat.mul_add] at q1
      exact q1.trans (Nat.add_le_add_left q2 _)
    have a1 := q _ _ n0.1
    have a2 := q _ _ n0.2
    change x*expand x 80 ≤ _ at a2
    change _ ≤ x*expand x 80+_ at a1
    generalize 2^408 = z at a1 a2 ⊢
    constructor <;> omega
  have b1 : 2^408 ≤ Nat.sub C2 (Nat.mul x (early x))%T2 := (le_of_eq (by decide +kernel)).trans (Nat.le_of_ble_eq_true h2)
  have b2 : Nat.sub C2 (Nat.mul x (early x))%T2+2^408 < T2 := by
    have b3 := Nat.le_of_ble_eq_true h3
    have b4 : (nat_lit 661055968790248598951915308032771039828404682964281219284648795274405791236311345825189210439715284847591212025023358304257) = 2^408+1 := by decide +kernel
    rw [b4] at b3
    exact lt_of_add b3
  have e1 := cut n1 b1 b2
  refine ⟨hx,?_⟩
  have e2 : expand x 81 = (C2-x*expand x 80)/T2 := (expand_succ x 80).trans (by unfold st; rw [show D*((82-80)*D) = C2 by decide +kernel,show (82-80)*D = T2 by decide +kernel])
  have e3 : expand x 82 = (C1-x*expand x 81)/D := (expand_succ x 81).trans (by unfold st; rw [show D*((82-81)*D) = C1 by decide +kernel,show (82-81)*D = D by decide +kernel])
  rw [e3,e2,e1]
  exact h4
def pw (y : ℕ) : ℕ := Nat.shiftRight (Nat.pow (Nat.shiftRight (Nat.pow (Nat.shiftRight (Nat.pow (Nat.shiftRight (Nat.pow (Nat.shiftRight (Nat.pow (Nat.shiftRight (Nat.pow (Nat.shiftRight (Nat.pow (Nat.shiftRight (Nat.pow (Nat.shiftRight (Nat.pow (Nat.shiftRight (Nat.pow (y) (nat_lit 2)) (nat_lit 430)) (nat_lit 2)) (nat_lit 430)) (nat_lit 2)) (nat_lit 430)) (nat_lit 2)) (nat_lit 430)) (nat_lit 2)) (nat_lit 430)) (nat_lit 2)) (nat_lit 430)) (nat_lit 2)) (nat_lit 430)) (nat_lit 2)) (nat_lit 430)) (nat_lit 2)) (nat_lit 430)) (nat_lit 2)) (nat_lit 430)
theorem pw_eq (y : ℕ) : pw y = powers y 10 := by
  have h (k : ℕ) : powers y (k+1) = Nat.shiftRight (Nat.pow (powers y k) 2) 430 := by
    change Nat.shiftRight (Nat.mul (powers y k) (powers y k)) 430 = _
    rw [show Nat.pow (powers y k) 2 = Nat.mul (powers y k) (powers y k) from Nat.pow_two _]
  simp only [h]; rfl
def N : ℕ := (nat_lit 1106135170572500695891942218396651242823468309379380347383926950216250597869443342636461845530322797379299938479018464551288855599)
def K1 : ℕ := (nat_lit 103489341799120590470792393740303770614024326550987278504923116250524617389583415254842436712955788924569507470892196037802094645949235200)
def K2 : ℕ := (nat_lit 37324800)
noncomputable def one (E a b : ℕ) (k : Bool) : Bool :=
  seqN (Nat.div (Nat.add (Nat.pow E (nat_lit 2)) (nat_lit 103489341799120590470792393740303770614024326550987278504923116250524617389583415254842436712955788924569507470892196037802094645949235199)) K1) fun x => seqN (Nat.div (Nat.add (Nat.mul (nat_lit 2) E) (nat_lit 2772669694120814859578414184143083703436437075375816575170479580614621307805625623039974406104139578097391210961403571829011482623)) K2) fun z =>
    gd (ex x fun y => Nat.beq (Nat.div (Nat.mul N (pw y)) D) a) (gd (ex z fun y => Nat.beq (pw y) b) k)
theorem ceil_neg {Z K : ℕ} (hK : 0 < K) : -(Z:ℤ)/(K:ℤ) = -(((Z+(K-1))/K:ℕ):ℤ) := by
  have h1 := Nat.div_add_mod (Z+(K-1)) K
  have h2 := Nat.mod_lt (Z+(K-1)) hK
  generalize (Z+(K-1))/K = q at h1 ⊢
  have hk : (0:ℤ) < K := by exact_mod_cast hK
  have h3 : (K:ℤ)*q+((Z+(K-1))%K:ℕ) = Z+(K-1:ℕ) := by exact_mod_cast h1
  have h4 : ((K-1:ℕ):ℤ) = K-1 := by omega
  have h5 : (((Z+(K-1))%K:ℕ):ℤ) < K := by exact_mod_cast h2
  have h6 : (0:ℤ) ≤ ((Z+(K-1))%K:ℕ) := Int.natCast_nonneg _
  rw [h4] at h3
  apply le_antisymm
  · apply Int.lt_add_one_iff.mp
    rw [Int.ediv_lt_iff_lt_mul hk]
    have e : (-(q:ℤ)+1)*K = -((K:ℤ)*q)+K := by ring
    rw [e]; omega
  · rw [Int.le_ediv_iff_mul_le hk]
    have e : -(q:ℤ)*K = -((K:ℤ)*q) := by ring
    rw [e]; omega
theorem exp_val {Z K : ℕ} (hK : 0 < K) (h : (Z+(K-1))/K ≤ 2^407) : exponential (-(Z:ℤ)/(K:ℤ)) = (powers (expand ((Z+(K-1))/K) 82) 10:ℕ) := by
  rw [ceil_neg hK]
  have h0 : (Z+(K-1))/K ≤ unit430 := h.trans (by decide +kernel)
  generalize (Z+(K-1))/K = q at h0 ⊢
  unfold exponential
  rw [ite_eq_left ⟨by omega,by omega⟩,neg_neg,Int.toNat_natCast]
theorem one_ok {E a b : ℕ} {k : Bool} (h : one E a b k = true) : ((start (E:ℤ)).toNat = a ∧ (ratio (E:ℤ)).toNat = b) ∧ k = true := by
  unfold one at h
  rw [seqN_eq,seqN_eq,gd_iff,gd_iff] at h
  obtain ⟨h1,h2,h3⟩ := h
  obtain ⟨x1,h1⟩ := ex_ok h1
  obtain ⟨x2,h2⟩ := ex_ok h2
  rw [pw_eq] at h1 h2
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  refine ⟨⟨?_,?_⟩,h3⟩
  · have e1 : -((E:ℤ)^2)/(2*1024*135^2*(unit430:ℤ)) = -((E^2:ℕ):ℤ)/((K1:ℕ):ℤ) := by
      rw [show ((K1:ℕ):ℤ) = 2*1024*135^2*(unit430:ℤ) by decide +kernel,Int.natCast_pow]
    have e2 : Nat.add (Nat.pow E 2) (nat_lit 103489341799120590470792393740303770614024326550987278504923116250524617389583415254842436712955788924569507470892196037802094645949235199) = E^2+(K1-1) := congrArg (fun z => E^2+z) (by decide +kernel : (nat_lit 103489341799120590470792393740303770614024326550987278504923116250524617389583415254842436712955788924569507470892196037802094645949235199) = K1-1)
    have e3 : normalizer = N := by decide +kernel
    unfold start
    rw [e2] at x1 h1
    rw [e1,exp_val (by decide +kernel) x1,e3,D_eq,←Int.natCast_mul,←cast_div,Int.toNat_natCast]
    exact h1
  · have e1 : -(2*(E:ℤ)+(unit430:ℤ))/(2*1024*135^2) = -((2*E+unit430:ℕ):ℤ)/((K2:ℕ):ℤ) := by
      rw [show ((K2:ℕ):ℤ) = 2*1024*135^2 by decide +kernel]; push_cast; rfl
    have e2 : Nat.add (Nat.mul 2 E) (nat_lit 2772669694120814859578414184143083703436437075375816575170479580614621307805625623039974406104139578097391210961403571829011482623) = 2*E+unit430+(K2-1) := by
      rw [show (nat_lit 2772669694120814859578414184143083703436437075375816575170479580614621307805625623039974406104139578097391210961403571829011482623) = unit430+(K2-1) by decide +kernel]; exact (Nat.add_assoc _ _ _).symm
    unfold ratio
    rw [e2] at x2 h2
    rw [e1,exp_val (by decide +kernel) x2,Int.toNat_natCast]
    exact h2
noncomputable def both (a b d e E : ℕ) : Bool := seqN E fun E => one E a b (seqN (Nat.sub D E) fun G => one G d e true)
noncomputable def rem (u : ℤ) (k : ℕ → Bool) : Bool := Int.rec (motive := fun _ => Bool) (fun n => k (Nat.mod (Nat.mul n (nat_lit 135)) D))
  (fun n => k (Nat.sub (nat_lit 2772669694120814859578414184143083703436437075375816575170479580614621307805625623039974406104139578097391210961403571828974157823) (Nat.mod (Nat.add (Nat.mul n (nat_lit 135)) (nat_lit 134)) D))) u
theorem rem_ok {u : ℤ} {k : ℕ → Bool} (h : rem u k = true) : ∃ E : ℕ, E ≤ D ∧ gap u false = E ∧ k E = true := by
  have g : gap u false = u*135-u*135/(unit430:ℤ)*(unit430:ℤ) := rfl
  have hD : 0 < D := by decide +kernel
  have hd : (nat_lit 2772669694120814859578414184143083703436437075375816575170479580614621307805625623039974406104139578097391210961403571828974157823)+1 = D := by decide +kernel
  have hz : (0:ℤ) < D := by exact_mod_cast hD
  rw [g,D_eq,show u*135-u*135/(D:ℤ)*(D:ℤ) = u*135%(D:ℤ) by rw [Int.emod_def,Int.mul_comm (D:ℤ)]]
  cases u with
  | ofNat n =>
    refine ⟨_,(Nat.mod_lt (n*135) hD).le,?_,h⟩
    rw [Int.natCast_mod,Int.natCast_mul]; rfl
  | negSucc n =>
    have h1 := Nat.div_add_mod (n*135+134) D
    have h2 := Nat.mod_lt (n*135+134) hD
    refine ⟨(nat_lit 2772669694120814859578414184143083703436437075375816575170479580614621307805625623039974406104139578097391210961403571828974157823)-(n*135+134)%D,(Nat.sub_le _ _).trans (by rw [←hd]; exact Nat.le_succ _),?_,h⟩
    have h3 : ((((nat_lit 2772669694120814859578414184143083703436437075375816575170479580614621307805625623039974406104139578097391210961403571828974157823)-(n*135+134)%D:ℕ)):ℤ) = (D:ℤ)-1-((n*135+134)%D:ℕ) := by omega
    have h4 : (D:ℤ)*((n*135+134)/D:ℕ)+((n*135+134)%D:ℕ) = n*135+134 := by exact_mod_cast h1
    have h5 : Int.negSucc n*135 = (D:ℤ)-1-((n*135+134)%D:ℕ)+(D:ℤ)*(-(((n*135+134)/D:ℕ):ℤ)-1) := by
      rw [Int.negSucc_eq]; linear_combination h4
    rw [h5,h3,Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
noncomputable def test (p : RayRow) : Bool := RayRow.rec (motive := fun _ => Bool) (fun _ u _ a b d e _ _ => rem u (both a b d e)) p
theorem test_ok {p : RayRow} (h : test p = true) : seedCheck7 p = true := by
  rw [←seed_eq]
  obtain ⟨x,u,m,a,b,d,e,q,t⟩ := p
  obtain ⟨E,hE,g,h⟩ := rem_ok (show rem u (both a b d e) = true from h)
  unfold both at h
  rw [seqN_eq] at h
  obtain ⟨⟨h1,h2⟩,h⟩ := one_ok h
  rw [seqN_eq] at h
  obtain ⟨⟨h3,h4⟩,-⟩ := one_ok h
  have g2 : gap u true = ((D-E:ℕ):ℤ) := by
    have g3 : gap u true = (unit430:ℤ)-gap u false := rfl
    rw [g3,g,D_eq]; omega
  change decide _ = true
  rw [decide_eq_true_eq]
  change ((start (gap u false)).toNat,(ratio (gap u false)).toNat,(start (gap u true)).toNat,(ratio (gap u true)).toNat) = (a,b,d,e)
  change (start ((D-E:ℕ):ℤ)).toNat = d at h3
  change (ratio ((D-E:ℕ):ℤ)).toNat = e at h4
  rw [g,g2,h1,h2,h3,h4]
noncomputable def all (l : List RayRow) : Bool := List.rec (motive := fun _ => Bool) true (fun p _ ih => gd (test p) ih) l
theorem all_ok {l : List RayRow} (h : all l = true) : l.all seedCheck7 = true := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h : gd (test p) (all l) = true := h
    rw [gd_iff] at h
    rw [List.all_cons,test_ok h.1,ih h.2]; rfl
end Wits.Gaussian.V14.Phase.SeedFast
end
