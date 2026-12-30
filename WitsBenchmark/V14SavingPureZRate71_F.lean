/- Lean 4.36. Condensed Section 6 proofs. AI-assisted. -/
module
import WitsBenchmark.V14Names
public import WitsBenchmark.V14SavingPureCharge








/- Source module: V14SavingPurePieces -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

def portion (f : Nat → Nat) (s : Nat) := blockTotal (fun i => f (s+i)) 500

theorem stitch (f : Nat → Nat) (a d : Nat) :
    blockTotal f (a+d) = blockTotal f a + blockTotal (fun i => f (a+i)) d := by
  induction d with
  | zero => simp [blockTotal]
  | succ d ih => rw [← Nat.add_assoc,blockTotal,ih,blockTotal,Nat.add_assoc]

theorem stitch_all (f : Nat → Nat) :
    blockTotal f 2000 = portion f 0 + portion f 500 + portion f 1000 + portion f 1500 := by
  rw [stitch f 1500 500,stitch f 1000 500,stitch f 500 500]
  simp only [portion,Nat.zero_add]

def Priced (m l p j cut : Nat) (f : Nat → Nat × Nat) : Prop :=
   lowEnough l j cut ∧ fits p j (blockTotal (spread m l j cut f) 2000)

theorem priced_join {m l p j cut a b c d : Nat} {f : Nat → Nat × Nat}
    (hl : lowEnough l j cut)
    (h₁ : portion (spread m l j cut f) 0 = a)
    (h₂ : portion (spread m l j cut f) 500 = b)
    (h₃ : portion (spread m l j cut f) 1000 = c)
    (h₄ : portion (spread m l j cut f) 1500 = d)
    (h₅ : fits p j (a+b+c+d)) : Priced m l p j cut f := by
  refine ⟨hl,?_⟩
  rw [stitch_all,h₁,h₂,h₃,h₄]
  exact h₅

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: SF -/
@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 20000
set_option exponentiation.threshold 200000
/-! Fast forms of `portion (spread ..)` and `blockTotal (blockTerm ..)`: `Nat` primitives and recursors, one packed table. -/
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Fast
noncomputable section
def expT : Nat := (Nat.add (Nat.add (Nat.add (Nat.add 0x1eaf4cf658aea96874b604ee26517a5c6c7c602e14d62dc504ee267ad60ae6f24b01670a787c04ee26a431babc582486f1e02caf04ee26cd8d6becadf81d07917fbd04ee26f6e91e77f3d121fab8049204ee272044d25e29baf41e4caba804ee2749a0879f4fc0f1c5a7c30e04ee2772fc3e3b65ee794480f66904ee279c57f6326c4ee8eeef4ef604ee27c5b3af8462ed9f1969338f04ee27ef0f6a3149d5fa18c468ad04ee28186b26392113584236106d04ee2841c6e39be8b117eb52aa9104ee286b22a259a0ba976a0e148304ee28947e6272493b3514bb895a04ee28bdda23e5e23e4f420da1dd04ee28e735e6b46bcf444916548304ee291091aadde5f9728146f57904ee2939ed706250c838427036a604ee2963493741ac46f3e4c227ac04ee298ca4ff7bf88103c0cc35eb04ee29b600c9113581c62f7d2c8504ee29df5c94016354998a23346104ee2a08b8604c8204dc2a6bd42f04ee2a32142df2919dec6a63f06904ee2a5b6ffcf3922b28a477cb5904ee2a84cbcd4f83b7ef3373051904ee2aae279f06664f9e72809b9804ee2ad783721839fd94bd2aea9d04ee2b00df4684fecd306f5babca04ee2b2a3b1c4cb4c9cfe55bf69e04ee2b5396f36f5bfed17bd4407b04ee2b7cf2cbecf477938fcc5ca604ee2ba64ea5c57e3f747eab7c4b04ee2bcfaa80f8f961d2a6382e8104ee2bf9065d8765ea0c6498604d04ee2c22623b70c3e38018515ca404ee2c4bbe1ab513598c2047cc7004ee2c7519fb5454578edbbfb69104ee2c9e75dd4e86e8e6aa5c7fe104ee2cc7d1c0a3ab18f1ec20eb3804ee2cf12da553c0f30f016f196e04ee2d1a898b5ec8829c4b08895e04ee2d43e572c4c1d2f82a0e17eb04ee2d6d415b85acef8100000000 (Nat.shiftLeft 0xd9ccd67696bc04ee1ee306bb677309674439fe1804ee1f0c622b8afc1164762255db04ee1f35bd9d0972fd22ace7b45104ee1f5f190fe2d7d80029a18cc004ee1f887484172aad5b2dc6af6b04ee1fb1cff9a66b8891fb2d499504ee1fdb2b70909a7502d40ae58504ee200486e8d5b77e0bfaf46a8804ee202de26275c2af0bb2de1cf404ee20573ddd70bc13603f1b9e2c04ee20809959c6a3b667e35feca304ee20a9f4d77779a380e3bd63de04ee20d35056833de60984a5bc7904ee20fcabd6e9f089600aea0c2904ee21260758ab9198e2bbbac5bf04ee214f62dbc8211fefdca7b92b04ee2178be603f9f29e5b3a0138104ee21a219e6120bc22286f25ef904ee21cb756d3f66f4049d4c82f404ee21f4d0f5c7b0caea3dbbc3ff04ee221e2c7faae95231afacc3d704ee2247880ae91095393aeb816904ee2270e39782269f5f27a358da04ee229a3f25762b7c01be5f038504ee22c39ab4c51f367f4808980204ee22ecf6456f01da360de98a2704ee231651d773d3728459aaab0c04ee233fad6ad3940ac87554290d04ee236908ff8e43ae60ab4d8fcf04ee23926495a3e268ab465dc84204ee23bbc02d1470450691ab18a404ee23e51bc5dfed4ed0d8bb248504ee240e7760065991686772ecc804ee2437d2fb87b5182b8a16cfa904ee24612e9863ffee788d4a88bf04ee248a8a369b3a1fadbe1130fe04ee24b3e5d62d63b72969cd3ebb04ee24dd41771a7cc049de4085af04ee25069d196285466d698c36fb04ee252ff8bd057d54f25a30e12a04ee255954620364f736ff0e703404ee2582b0085c3c3899a7642d8304ee25ac0bb010032478a2d0bff304ee25d567591eb9c63241522bd804ee25fec30388602924d345d30004ee2628 5120)) (Nat.shiftLeft (Nat.add 0x6d7704ee17749e4df85a451c638731e004ee179df97fc554615266cdad0804ee17c754b2ed3a565b4f694d8704ee17f0afe7700c2f954d4ede5e04ee181a0b1d4dc9f85e90d286fc04ee184366548673bc154aa7cb4104ee186cc18d1a098617abe18b8004ee18961cc7088b61c3e5f2048204ee18bf780251f95a782aaacf8b04ee18e8d33ef6537b92ac3ce25a04ee19122e7cf599d0719d388f3004ee193b89bc4fcc6473308d84d104ee1964e4fd04eb42f5998ace8604ee198e403f14f677570bded42204ee19b79b827fee0cf5bb975a0504ee19e0f6c745d20f2fdd21811e04ee1a0a520d66a28963a549c6ee04ee1a33ad54e25f86ef493c058e04ee1a5d089db9091330fe8373ae04ee1a8663e7ea9f3986fb0aa49c04ee1aafbf337722054f751b884304ee1ad91a805e9181e8a35f6b3304ee1b0275cea0edbab0bcdef69f04ee1b2bd11e3e36bb05f902306404ee1b552c6f366c8e468f907b0b04ee1b7e87c1898f3fd0b8b095cb04ee1ba7e315379edb02ace89c8d04ee1bd13e6a409b6b3aa51e07f004ee1bfa99c0a484fbd6da95ad4b04ee1c23f518635b983586f3beb004ee1c4d50717d1f4bb4e43bcaf004ee1c76abcbf1d021b32cd0bd9d04ee1ca00727c16e258e9b74df0e04ee1cc96284ebf962a56b49d46304ee1cf2bde37171e455d7d09f8504ee1d1c194351d7b5fe1ce99f2c04ee1d4574a48d2ae2fc76d48ee204ee1d6ed007236b76af2230870404ee1d982b6b14997c745bfbfcc804ee1dc186d060b4ffaa6194c23e04ee1deae23707be0baf70b8065304ee1e143d9f09b4abe1c78254d604ee1e3d99086698eb9fa46f967904ee1e66f4731e6ad647465b10d604ee1e904fdf312a7736ec7f667104ee1eb9ab4c9ed7 (Nat.shiftLeft 0x4ee0e920ec1dc4f3b455de2f8f404ee0ebb69a920e2249a050fc75b04ee0ee4c491c05e758781a0b9db04ee0f0e1f7bbac4396bef0dd2c804ee0f377a6710137ba5692e703804ee0f60d553c04c47920c394c0604ee0f8a3041cb6ea88ff4c47bd304ee0fb38b31317aa9fd3fc5710c04ee0fdce621f27057380a90f8ec04ee100641140e4fbb9e72db3c7e04ee102f9c078518e28e96b7c0a204ee1058f6fc56cbd7669499661004ee108251f28368a5848b52695804ee10abacea0aef58469a1462ea04ee10d507e2ed5ffb0ae070471604ee10fe62dd2aba992f7e56660f04ee1127bdd8c2ff3e1294166bef04ee115118d5b62df512425f60bb04ee117a73d40446c98caa3fa86404ee11a3ced3ad49c6dfed2502cc04ee11cd29d4b136f86a2cdc8bc804ee11f684d7100e69898b92bb2404ee121fdfdac9d0259c2bd364a504ee12493adfde7c38003089b80e04ee127295e64e12ac13bd00412004ee129bf0ee18938d34f4e0e7a104ee12c54bf73dfee6c1fc34ef5b04ee12eea701be54c418f764f82404ee1318020d999530980b38fddc04ee13415d1acfc0379d5cd8587304ee136ab82960d5e48711c9bbed04ee139413394cd642b34ff3386204ee13bd6e4a93c15d803d9a3a0404ee13e6c95d3597404c0163892104ee141024713257f674c2534a2504ee14397f868a038b58a7ccfda004ee1462da9d3c9a0a55d993804604ee148c35b54a1b7eca7fc90af404ee14b590ceb287f414c2ef32b304ee14deebe975df7592cbe6e8bb04ee1508470594220ea2c3f07a7504ee1531a2230d4fcaa2d4ab917f04ee155afd41e168b4f1281733b004ee15845862106cd8ebe891c31904ee15adb3839a5c41f140d8fe0b04ee15d70ea67f36fb5f5c09ff1704ee160069cabefd109465a13d1404ee1629c4f059ae8cee897a8b2004ee165320174f4b7bcbf3d118a404ee167c7b3f9fd3e88ad13f715704ee16a5d6694b47de894ebf7d4104ee16cf319451a7692599aa80be04ee16f88cc0b2f293bddfb91c8204ee1721e7ee6f2969b04f034d9c04ee174b431d864bf65b1600 5120)) 10240)) (Nat.shiftLeft (Nat.add (Nat.add 0xbeec6a7fbd80d5b0751604ee074d1995595209a7f8037caf04ee0776743fa30bb28092d3ddc704ee079fceeb47acc368b0772b2404ee07c92998473547be5ba252bd04ee07f28446a1a54adf9f699dbe04ee081bdef656fcd82a8740b08b04ee084539a7673bfafd1efa8ac304ee086e9459d262beb572c9874404ee0897ef0d98712eb18f3f5c2c04ee08c149c2b967564f814d1ade04ee08eaa479354540ed5643300404ee0913ff310c0af9e91bd1639404ee093d59ea3db88ca0e006d8d004ee0966b4a4ca4e0472b1520e4c04ee09900f60b1cb6cbc9e80ddf004ee09b96a1df430d0dcb6c07cfb04ee09e2c4dc917e3c31099d7c0704ee0a0c1f9c89b3ba17a703c70a04ee0a357a5ddcd155ee9f3ea55c04ee0a5ed5208ad71b1402f8b9b704ee0a882fe493c514e5e33c023d04ee0ab18aa9f79b4ec25171d87a04ee0adae570b659d4075f62f16704ee0b044038d000b0131f375d6c04ee0b2d9b02448fee43a376886504ee0b56f5cd140799f6ff0739a504ee0b8050993e67be8b452f93f804ee0ba9ab66c3b0675e899515a704ee0bd30635a3e19fcee03c987a04ee0bfc6105defb733a5d8a51bd04ee0c25bbd774fdecff1641d24104ee0c4f16aa65e9187b1f86066104ee0c78717eb1bd010c8ed9360404ee0ca1cc545879b2117a1d04a004ee0ccb272b5a1f36e7f792713d04ee0cf48203b6ad9aee1dd9d67b04ee0d1ddcdd6e24e98203f2ea9004ee0d4737b880852e01c13cbf5004ee0d709294edce73cb6d75c22d04ee0d99ed72b600c63d20bbbc3b04ee0dc34851d91c30b4f38bd23404ee0deca3325720be90fec2847a04ee0e15fe14300e7b2f5b9baf1b04ee0e3f58f763e571ee23b289d304ee0e68b3dbf2a5ae2b7101a810 (Nat.shiftLeft 0xe04b9c6ed88504e9fbe11d78f96b68e979c6acee04ea251a863d178e1f4c05b0220304ea4e5548d749fb2b702ab0c5f004ea77916552e5f7c562ceede2c504eaa0cedbbb4128385e52ed7de004eaca0dac1bb18fe5e82a79a4b704eaf34dd67f8d9148ee8fa6e23e04eb1c8f5af22bedf8e64ffeb82b04eb45d2397ee3c6ace8b3cef76d04eb6f1672310c9b3ed17f9ed31d04eb985c0513fe4aae5d0fca895304ebc1a2f233111324468e467d3004ebeaeb39999d91f566428a9d9304ec1434db52fcc3a5cffba6f3e704ec3d7fd76a8803ebf19482367704ec66cc2deb990db3b1924339d904ec9019dee189fb218ddce61ce204ecb968ea57b54595ba91fe0ac104ece2b9505975c5af40f1a46ec804ed0c0b10f226b34f1e6596758904ed355e2c2d23a59b63a281b6e104ed5eb2a215c8930253e380e49f04ed880872b771d13d843fc9597a04edb15f9e1d7c1554fb1a8a640904eddab824534473a24facff297f04ee04120564285fd3c9aab3fbf304ee2d6d415b85acef810000000004ee043b5ff3580eae8e97d4defb04ee0464ba83e2a40e0a7fded58504ee048e1515c81ffd9b6613afec04ee04b76fa90882889f4e14998e04ee04e0ca3da3cbba743be218c204ee050a24d399fb9e7833dc0edc04ee05337f6aeb1240093ac1b83004ee055cda03970faa8555b1ac1404ee0586349d9df3e94a8a29dce404ee05af8f38ffbf07b6de07980604ee05d8e9d5bc711128578785eb04ee06024473d40a10fcfd45aa1404ee062b9f13468a1292d63d631404ee0654f9b413f12147e9c96a9404ee067e54563c3f487a3fa3d55604ee06a7aef9bf749387dfe6133604ee06d1099e9d910dced308ef3104ee06fa6444d694c2ad21e48f6504ee0723 5120)) (Nat.shiftLeft (Nat.add 0xf22104e29941a6b923b5fedd9c08aa8704e2c23d1ac7a0569a16780ab41204e2eb39e6a46f774884816fad1904e314380a5ad554f120155f68b704e33d3785f6168aff2bb739eb1604e3663859817813654cfac56c4104e38f3a85083f46a0a588583b6d04e3b83e0895b1dbbbec3aff5cb704e3e142e43515e8528658a2bb5b04e40a4917f1b1e093a0e427ca6a04e43350a3d6cc97454a09936e1504e45c5987efad3dc78aa42c079f04e48563c4479b64177fde9c7e1c04e4ae6f58e9def8d274ed191e1d04e4d77c45e1c04938fce1872a7c04e5008a8b3a8801320c99a7f87a04e5299a28ff7f2b4e14c748716904e552ab1f3bef30ca1c1275d42d04e57bbd6dfb21d992d955b890d004e5a4d11548614c47cdf456188b04e5cde6152ef80e3e604a9a7c8f04e5f6fc6dba310384f6382ab5f604e620141ef5576ee60fc460713e04e6492d28ebb6f1eb61dcb037be04e672478ba89b8ce0f12d1ad18c04e69b634737519ed82d12aaba4b04e6c4805ba325e5ab0aa7fe836804e6ed9ec8f7657dff1febe0fe5404e716be8f3f5de348bf01f0094304e73fdfae865cefce118d52d91604e7690226d7b0dcaa3425809b0004e79225f83ea841d051e518489f04e7bb4b22c692160ec012ca892904e7e471a67abdaf1219e4567a6a04e80d9983667ac1685c5b9a3c5004e836c2b995196084023db819c204e85fed4911e9febf202451299604e8891931e83d6d5e80a8d6427304e8b246742364dc94c0a9f01c7a04e8db750fceb1db856baaff7b9504e904a504f5765848184db63d5604e92dd653a3049feb84e5ca255504e95708fbe2af5e78b426c242ff04e9803cfdbfc99ef609ebdfcbda04e9a9725945a6cb6a681a23453c04e9d2a90e7f9aac (Nat.shiftLeft 0x4d9d34ae76c3d7adda315acc75a04d9fbfcc1c36001f26a0444cedb04da24aff17f6325ed6047c8c77204da4d6476ab76e7dfdc6469013b04da761a5152cba6b5c0a2b92bb104da9ed18180921f388e69dd3cd104dac78a073ffb6c1279b3838e8304daf043e29c3905d17c99ad0ac804db18ff13a07cc2ea6afe443f1e04db41bb9a57f8d7bc064c842fa304db6a7976cddfd69211542fc27f04db9338a90d64afa8643e9a9c2404dbbbf93121bab12e009d8444fb04dbe4bb0f161587482593c6712004dc0d7e42f5a93c156417d742d204dc3642cccbaa37b0b35020603c04dc5f08aca34d403485092bb55b04dc87cfe287c779bdda45a6baaa04dcb0986e844e666f57e83d196304dcd96250a417e6745b774b861b04dd022d88f25a38040ffa6baa8504dd2afa177a4bf76482f1d9f73a04dd53c7fc47241eedb967b6365e04dd7c9737641a070cc51b1fb80f04dda567c8dc656646d9c52df18404ddce39b0bb3e513c6277c667d304ddf70cef0bdd3aac171650bf5904de1fe183d97af37611e849c8ca04de48b76f2f50aa9ee545b664e604de718eb11897ed52b15d7717f104de9a6749a08aa6e83a157d260204dec34138d26320e3fd04e2113d04deec1c7eb95c02fb4787e2533004df14f91b60b053174cedbc2a7004df3dd70ed39b75583cc07355b004df66b6591d592c1859267a958f04df8f96fa492597ef0d5e43ce5e04dfb878f2623d37b40453b7a32304dfe15c4173dce8823f4f95632f04e00a40e78941e5bb2cc0bc239b04e03326e4ada9c909bf1f5dde0d04e05c0e38ec528a6583ea1d6e2a04e084f6e4507a8015babd18472004e0ade0e6e5605eb46c82dcbabe04e0d6cc40b643393182bf4dab9604e0ffb8f1ce6280d5def47483a804e128a6fa38fe0546722142492204e151965a0155f487545a40aac804e17a871132aadafedc7c33dd9104e1a3791fd83da378b7f8ae252804e1cc6c85fd4f972902bc95e0e804e1f56143ad225daf5f309ef70a04e21e5758f2f7fd1a0e53b877b104e2474ec5da12d9e907ef6f519804e270478a6db5b71112e646 5120)) 10240)) 21504)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.add 0x501041680c01efc9b75b04d2b169016c0130b30bac62756804d2d9df062b8ce582bbf2ae20c704d302565e5a03b73d3746de2eb304d32acf0a028533f22077f6f4bd04d353490930314701a75aacf21304d37bc45bee28391f979de8881504d3a44102478ab05667b8f0f96f04d3ccbefc4779b00a47f33f86ec04d3f53e49f91698fc3185fb813e04d41dbeeb6783294cf5d72026fd04d44640e09de17c804dce4d262d04d46ec429a7540b7fe94342989904d49748c68efdac9e7e8609525c04d4bfceb76001939ada00c859fc04d4e855fc258351a2edf348617a04d510de94eaa6d556e2482617c704d5396881ba906acc2483b42a1204d561f3c2a064bb9077cc8dcc7004d58a8057a748cead050ddaa15b04d5b30e40da6208a96b3344d79804d5db9d7e44d62b8ecf7ea2561004d6042e0ff1cb56eaedf751cd3b04d62cbff5ec6807d329f34c85b704d65553303fd318e79eb9edc3b704d67de7bef733c25630407096f204d6a67da21db199dd9c0024eecc04d6cf14d9be7492d089e65cca7404d6f7ad65e4a4fe189d5e125cb604d72047469b6b8a39867347fb5104d748e27bedf14354131022b19e04d7717f05e75f93294053c04e6004d79a1ce492e0411d4c02c9c4a304d7c2bc17fb9d723ac611c2b78604d7eb5ca02cc1a935a2491708e604d813fe7d3177c66e4a02e742d904d83ca1af14eb07f4ae0294b3fb04d8654635e247098b58660e168604d88dec11a4b7c4aa7eb0dd9a4a04d8b693426769908313f0f9298f04d8df3bc835892201dafd55c0f604d907e5a31a438bd278ce3eb28404d93090d320c63e6286ef71abef04d9593d58543f07e4a60c00586404d981eb32bfdc14539093f875f504d9aa9a626ecbed752d7bd336f0 (Nat.shiftLeft 0xa00a4954be6904cb71ca8809120c6f7698b1251b04cb9a03bdba06bc7ee491b40f9104cbc23e44dbc43d8638111db21a04cbea7a1d795965fe99c1d68c5a04cc12b7479dd56925813f6f7a5904cc3af5c35447d6ffbf5221a83004cc633590a7c09c5c88444f3e4b04cc8b76afa35002d87e51859c2904ccb3b9205206b0e0bc2f01f79504ccdbfce2bef5a9b5dfadb9365d04cd0441f6f52e4d6f1475e3d88a04cd2c885cffc258fd1edc0ec92804cd54d014e9c3e62d66cfb1ebb504cd7d191ebe456bad02e34d3c5104cda5637a8859bd0bc36e0d58d804cdcdaf2853140abf3dc6f8490804cdf5fc282987e225d799a35bed04ce1e4a7a16c92d89d25472f0c504ce469a1e25ec342456b065019f04ce6eeb1462059a2080526745fb04ce973d5cd62a609e698639c3b904cebf90f78d6fe5b63712dea4ab04cee7e5e492ebe47b242898272304cf103c23f1b474fe8e68757fe604cf3893b5b4e00c5302056f83e904cf60ec99e7857c8f45ff15f04904cf8946d094bbf4d16875ce26f504cfb1a259c79b0141cb18a4368e04cfd9ff358b3a8b162facaf03fd04d0025d63eab2d894c4ae086c4e04d02abce4f11c8d17320a5a356304d0531db8a990a90da5f500a41d04d07b7fdf1f288a01e1d4c38e9804d0a3e3585cfdea9a474b26c12a04d0cc48246e2ae29ce555528cc804d0f4ae435dc9e6f2858695559b04d11d15b536f5c9a9b95c7ef87204d1457e7a04c9b9f9e7ac96dddf04d16de891d26144465a2bad91c804d19653fcaad852214b0ecab64104d1bec0ba994b2a4ef2c5b8288804d1e72ecba8d670c895cf2b2f0604d20f9e2fe49726bf92a68c873a04d2380ee757aaaaa06fcb602a7f04d26080f20d2eb815e9e24da0a504d288f4 5120)) (Nat.shiftLeft (Nat.add 0x120203cb1e9eb38bc814b4418e9cec6a03eb77e6b394d4174551905a2c30040ce509d42aaa05d98535cfa7fa042f6f38762ef32393706efc28c204531ff15690095321b5a765c2f0047801042a80408ec8ae4249193a049e1c9451ef70e94980a62d6f8d04c57d1ba104914831067ccc64a004ee2d6d415b85acef810000000004c5a522dfebb239285a398bf95f04c5cd2b6ea07434286acf093dee04c5f5354d2dd8534f71e578053f04c61d407b9ee00d0cbcdf16577904c6454cf9fe8d3423b34d7b38b704c66d5ac857e1f7aedd80467ac204c69569e6b5e0e322eb2d326e8604c6bd7a55238cde51ba31884a3404c6e58c13abe92d6d5d6cf8190d04c70d9f2259f9710b23b5d509cf04c735b38138c1a6269ee6b6f0c704c75dc93053462624ab0581d29604c785e02fb48ba6d67583d44cbf04c7adf87f67973a7c8498ddb11004c7d6121f776e4fc9beb49ca90c04c7fe2d0fef16b1e6720c87367a04c8264950d99688735c419ce64c04c84e66e241f4578cb21fe40b0d04c87685c43336ffcd277752d41b04c89ea5f6b865be50f70e2516e504c8c6c779dc882cb8eaac9f9f8404c8eeea4daaa6412d634241ddf604c9170e722dc84e61612466c55904c93f33e770f703958c6655b28404c9675aad7f3b6c9b3d4ac42f6404c98f82c4639ef1d784cec9688b04c9b7ac2c292b5846354e442a6304c9dfd6e4daeac17ceb41b43b8604ca0802ee83e7abae161587e9b704ca3030492f2cf1ac011ade9f0804ca585ef4e7c5caebdc91c154bd04ca808ef1b8bdcb88c6ccd1b98504caa8c03fad20e446d56e70e0a504cad0f2decffb62961ebf5e4fbc04caf926cf2c59f095c31ed040cb04cb215c10cd499516f68c05ee3304cb4992a3bdd7b3 (Nat.shiftLeft 0xa02a730f04f0e42824909d4fb500a58045eda56c2e8c101ea91be200ab0397f13aa19153408d3b8e2700b0b5ed137f135b25ab9437fc0b00b698d63aa95143890ba2f0270500bcadf1a7a145dcff429ede69ef00c2f6eb67e152ac485c7beac24600c9757dcb22892812453080b7c800d02b71dcf459da7cd526664ccf00d71a9fe26126b87ce52faf3e6800de44efdbc242ce29e4f1e7634500e5ac5a0ae70fe8baddfc061dc900ed52e77db41b406201c534ced900f53ab29d6054a0fb716497763a00fd65e7c277c08718eb0780f2600105d6c5cdcc5570adbf9fc39df1010e8f9ec67f0f99cbfae88a659a011792d87d4cace5e7443b584aec0120e2ed354af52f7b577f620864012a826c5244f2089b2efa0ccee2013473fb0ce604880fb0ea4926f0013eba552ce5607d06f86b5f495e0149584dc9651abf4578768e8304015450d00fb9acbf6bcc8e4bd595015fa6e010d0927230b486c8be0b016b5d9b956e79ae5f386977c1a60177783af97f5b9817341a5b0bc30183fa120eb4ca4098e1e000bc620190e69106b0bec191808f54164e019e414564fd475ac56098403a8a01ac0ddaf9139a0b1d30fe3ecbb201ba501ce0b74759716a53c9b80101c90bf692ec9321de2788a31b7701d84574f3d356e3144b86a332c001e800c771b242da8136b168498601f842412b80d9ea4f0ba90677d202090e5a2141207af231a670da64021a69b06e7ca902e6f4c75fb1cd022c59098f3b72583bdf5c4e7493023ee153afcded2cad53e48cc44a025207a707c677e118456ba599090265d1474081b3095028481ca8b3027a43a4e7a03e5e54abda0d699d028f645eedd7b65a1926f6f8c64402a5394432842f34975085ca4f5502bbc8551c66eb6480a94f39941a02d317c54002ab15419a9f71015302eb2dfd1409b0371a3aa49e129c0304119bb45570ec3c3749d683d0031dc978b3e3f12f53303da2277703385ca5fe5addbddd7356176a8c0353d271c994c6b5e5ac19cd7aa90370326897c1411f5002e380637a038d84574aa544fb5495324bb3eb03abd04d488dd2b19278a63a 5120)) 10240)) (Nat.shiftLeft (Nat.add (Nat.add 0x6a7e8d387e27504f4bfdbe4d001b4bc221a9c0958d846763ab9e001c3486a9e22a62a7602d445bf2001d250c22eb1dda9dd43381ac02001e1d94ab784564ae94a124802f001f1e649614c4d87eb2c605a525002027c27beb6b352d84d0f0c079002139f7502f0e832de3d4ba34e30022554e742867b15bf8cb7aaf6800237a15cbeef1bcd63d91e8cc4f0024a89dd3d27e7629ce894ca3be0025e139b67b63ca5122e50ec0630027243f63c756a83367f565f3f600287207a8693c798e9b3fd1de4b0029caee465271bec15028736903002b2f520dec3bbe7ea00dc2f1cb002c9f94f8285474508b1512aa86002e1c1c416fbb0aa6545944d0ac002fa5508577304746946ec9702a00313b9ddc01057423e6d719670c0032df73f694258c228497c2e1fd003491463f3083dd441cb24dd99c0036518bf80960fa760847a73988003820c05c4e1ed20ada24ab7f970039ff62c20aa71e84d32158803f003bedf6bd28b4423545f0ccb5db003ded04439b9c0876197644235a003ffd17d2c08dd6bb36e7efe58f00421ec295fd8aa2f8caa03d3aa40044529a8ea9b4a33033d4c8dfd60046993abd49ef337678059463430048f3434c2d24fd57989e14f825004b6159bb73eb16d20f8aeba9a4004de4290e8f9bb2d815bf83a7fb00507c61fb456a34c6e602cc9e1300532abb1a425d1ff6d272912aaf0055eff1194d8891bb96db3378260058ccc6ef2655d52eb6c15472a0005bc206111d1a4c3c2805b5f3e4005ed07eaa74b980fd3c7b7808e30061f907d59c8bd6e3ba1d6665e100653c7fd75245271972089e1c7a00689bcc5bbc1cba780ab896304f006c17dab58c02b27a140f3fce82006fb1a01f3d3e2f9d51d6d63a7700736a19fe7e63863ee0490d71880077424e29da2ac3b4a3d5846f58007b3b4b30b24cce5788d3dc1d8f007f5628a5a030b7c927ab72871e008394076b4fdb95e19e001e92060087f61203ea4392c2d5add6419d008c7d7ce324db0f7b97a2d2944700912b86c30ce2dff5f9cc7b39c000960178fba5d305cf9eb3f530fb009b00a7dd72f01710f2b77eca1e (Nat.shiftLeft 0xa61d895190be9e0f00060bcbb4cdfee51e9f9a633fe200063f5aa0c65fb4759b59b60df9000674a13759711ea6a8aee35e690006abae1dcf669757315d54a5330006e4907654ae531e2ca6e68a3100071f57e422f666de22efddc14b00075c148fcdabece851e9a5c98600079ad72bb322b7684bff6901f50007dbb0f8939e2b6da6c9e4b78f00081eb3ca4f7e49af3c466dc7f3000863f20ccddeacb5fd55aa8d1d0008ab7ec90d00627196c26bc9740008f56daa5de3045dab47ec7124000941d303cc7d507babc866d0e6000990c3d5b611c9bed8ed7e70070009e255d38f28937d00ff77fe44000a369f69dac4d48325dc88e67f000a8db7c45479772b24985fa7e2000ae7b6d44f0f17f731c7dc7f0a000b44b557497b67a1b466defb22000ba4ccddbbf93434b7f4735e5b000c0817d21f1fbab6af821385c3000c6eb1802ee7d48872ebb34731000cd8b61c6b9e0d1444e0f6b276000d4642cbdad1b26eb3a2933ce2000db775ac0a628ab64e0e5dbc02000e2c6ddb57e1052c61bb753a88000ea54b817e87862e70fe2ee4c3000f222fd86e26d58f9063a6b63c000fa33d356d73c4a831d128697400102897128a38da4d5e3c31b55d0010b262185a043c704f2ba35e3e001140c4280e002f4fa40cde64e60011d3e465dcbb5ef92c2ee4a64400126beb43c4bdc7a762692ab449001309028caadf7ac6d1115e9f7c0013ab556fd76fb7db9371d2bc53001453108cd554e10536c52fa6ba00150061ffb668c1a9a2f32de9860015b3796dc0707245d8116455b100166c8812862be62bb947a5356000172bc0cd7016e6f695ee97ecd40017f1582fb893f5e7d62ea44d530018bd848adf59459af96163e64f0019907dff9818c74cc511cae964001a 6144)) (Nat.shiftLeft (Nat.add 0x347e82b6000156d69eda511a3254b764c587000162423205a095605ff1e8493800016e0f282725bb1c907884d06100017a40bfb729a22ef892890d74000186da52d7d72f258603a6a18f000193df58412241da47abb1d4460001a15364348a906662f6dcd1cd0001af3a2978fd323536e89b4cd20001bd977a5f1a195aeb268560fb0001cc6f49ce2506ca5fad918b1a0001dbc5ac59ebe82a70401f18dd0001eb9ed961ef04817fc9fe73e90001fbff2c3a19e86594ee77ebf000020ceb255d5ea38a10a811542e00021e676baa87a11b4079fdf5b400023078cdab97331af76931eeb60002432442e80ecfa58aa387b5170002566eed427afe78343733545a00026a5e1a61a40e13f069c9b58f00027ef74525c6db44691677163e00029440172a3c448ab0fa9176840002aa3e6a53f94dd832e927a2e30002c0f84a6d558117d357b9d0220002d873f6cf88be325d783b7c3a0002f0b7e41a557288bf5b99feea000309cabdfa581553af967a17d8000323b368fe78cd074eb2541b0000033e79047d004add85bbb427a300035a22ec88d53628100cbda849000376b8bbf76bf231d0443d9d4b000394424e77f7207ee23c9f339d0003b2c7c2bc6bff66d29d99a0db0003d2517cb4f2aba247b21a18e10003f2e827de5f5bce1c362e511800041494b9a456e87dd6ace253100004376073d7c65baec86d0f344600045b54e73a5ad8c07d3dace3f90004807bf61facf40fb2483038ce0004a6dfd724d88885159d54d0b70004ce8b17ff40437c6b84c50acb0004f788a063427e0d35754fdbf6000521e3b503ab8fb3dc6b27157f00054da7faaab89370e086ab960d00057ae1796d849f894b925046920005a99c9ffac1b3172ded67a4260005d9e64705 (Nat.shiftLeft 0x2cc0000000000000000000000300b33000000000000000000033921a3360000000000000000375b49a15d4700000000000003b6b9f4697e26be00000000003fc85444d349a4dcc20000000447703e6ef58361d06e5a0000497db2d5b7bdb23a89bd756104ee2d6d415b85acef810000000000004bf065c9cb238d20b73e786500004e77f8f4a5647df37992baa5000051151e5b622fb0048be69a09000053c88df130a4844f321ac4050000569305c9e4ce92af122cc2ee000059754a4e385b11f26972db5e00005c702671c8e4f132219a653e00005f846beae2af6b2bef0c9146000062b2f36c27256f3e3e93375c000065fc9ce01ef705e6ed73210b000069624fa6c834fc38f0bed0df00006ce4fad53156c7c92422c57300007085957732a6e17b3ce2be8d000074451ed35826f108792e5341000078249eb10e97360f82fe82f400007c2525a126ebd0531849ef1600008047cd48c41f0b47889050d20000848db8aec7f9ce6759acd333000088f8148bd41afab87274ece700008d88179cf53bfebe8740b42f0000923f02f90f6c76b27f13b6520000971e226922c07ac7e8cb59fa00009c26ccc380b57dd7d0fc0eed0000a15a644a0b608b001c32aa700000a6ba570b984e818a282679d90000ac481f4891dbde82270e96610000b20543daf2adef8eed4ec41b0000b7f358a1b7e331923476a95a0000be13feefe784603d481332710000c468e5ff49bb9d184d7444140000caf3cb66f45b59b8f2e6e1a10000d1b67b95c94ba19cd8cd18660000d8b2d251098a463b26b57fca0000dfeabb371f8997cc9dd304400000e7603246c4e20df2b5740a2c0000ef15446aa87dde5eabf694ab0000f70c1009bba2512a54727ac00000ff46c59c4d8201d5e66ed11b000107c7a8461e5582cf04829d1e000110910e7594556503d4c10b55000119a562883e59d568a7ac5f84000123072374d1593ac9f94c36a000012cb8e57acf80e560fc8679da000136bd52d80931616aaf762f6e000141172c8429c3c405157643d200014bc94af283a6c706 5120)) 11264)) 21504)) 43008))
def digF (k : Nat) : Nat := Nat.land (Nat.shiftRight expT (Nat.mul 112 k)) 5192296858534827628530496329220095
def tim (u v : Nat) : Nat := Nat.div (Nat.mul u v) 100000000000000000000000000000000
/-- for `n < 2^32` -/
def partF (n : Nat) : Nat :=
  tim (tim (digF (Nat.land n 255)) (digF (Nat.add 256 (Nat.land (Nat.shiftRight n 8) 255))))
    (tim (digF (Nat.add 512 (Nat.land (Nat.shiftRight n 16) 255))) (digF (Nat.add 768 (Nat.shiftRight n 24))))
def loF (n : Nat) : Nat := Bool.rec 0 (partF n) (Nat.ble n 4294967295)
def hiF (n : Nat) : Nat := Bool.rec 100000000000000000000000000000000 (Nat.add (partF n) 20000000000) (Nat.ble n 4294967295)
def bellHF (i : Nat) : Nat := Nat.succ (Nat.div (Nat.mul 3989422804014326780 (hiF (Nat.mul (Nat.mul 25 i) i))) 10000000000000000000)
def bellLF (i : Nat) : Nat := Nat.div (Nat.mul 3989422804014326779 (loF (Nat.mul (Nat.mul 25 i) i))) 10000000000000000000
def posF (e : Nat) : Nat := Bool.rec (Nat.succ (Nat.div 10000000000000000000000000000000000000000000000000000000000000000 e)) 100000000000000000000000000000000000 (Nat.beq e 0)
def ratF (a b : Nat) : Nat := Bool.rec (posF (loF (Nat.sub a b))) (hiF (Nat.sub b a)) (Nat.ble a b)
def minF (a b : Nat) : Nat := Bool.rec b a (Nat.ble a b)
def quadF (l b j : Nat) : Nat :=
  Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul l b) 100000000000000000000000000000000) j) j) (Nat.mul 1600 (Nat.sub (Nat.mul l 100000000000000000000000000000000) (Nat.mul b 4611686018427387904))))
def linF (u m l b j : Nat) : Nat :=
  Nat.add (Nat.succ (Nat.div (Nat.mul u (Nat.add (Nat.mul (Nat.mul 80 j) m) (Nat.mul (Nat.mul 10 j) j))) (Nat.mul 1600 m)))
    (Nat.succ (Nat.div (Nat.mul (Nat.mul u u) (Nat.sub (Nat.mul b 4611686018427387904) (Nat.mul l 100000000000000000000000000000000))) (Nat.mul (Nat.mul l b) 100000000000000000000000000000000)))
def upF (m w h i : Nat) : Nat :=
  Nat.succ (Nat.div (Nat.mul (Nat.mul m w) (hiF (Nat.mul (Nat.mul 1000 m) (Nat.sub i h)))) 2951479051793528258560)
def rateF (m l j cut : Nat) (f : Nat → Nat × Nat) (i : Nat) : Nat :=
  Bool.rec (linF (upF m (f i).2 (f i).1 i) m l (ratF (Nat.mul (Nat.mul 250 j) i) (Nat.add (Nat.mul 249750 j) (Nat.mul (Nat.mul 625 j) j))) j)
    (quadF l (minF (ratF (Nat.mul (Nat.mul 250 j) i) (Nat.add (Nat.mul 249750 j) (Nat.mul (Nat.mul 625 j) j)))
      (ratF (Nat.mul (Nat.mul 250 j) (Nat.sub cut 1)) (Nat.add (Nat.mul 249750 j) (Nat.mul (Nat.mul 625 j) j)))) j) (Nat.ble (Nat.succ i) cut)
def spreadF (m l j cut : Nat) (f : Nat → Nat × Nat) (i : Nat) : Nat :=
  Nat.mul (bellHF (Nat.add (Nat.sub 999 i) (Nat.sub i 1000))) (rateF m l j cut f i)
def totF (g : Nat → Nat) (s n : Nat) : Nat := Nat.rec 0 (fun i v => Nat.add v (g (Nat.add s i))) n
/-- `blockTerm` -/
def trialF (l w h i : Nat) : Nat :=
  Nat.div (Nat.mul (Nat.mul l w) 10000000000000000000000000000000000000000000000000000000000000000) (Nat.mul 10 (Nat.add (Nat.mul w 100000000000000000000000000000000) (Nat.mul (hiF (Nat.mul (Nat.mul 1000 l) (Nat.sub h (Nat.succ i)))) 295147905179352825856)))
def barSq (f a d : Nat) : Nat := Nat.sub f (Nat.succ (Nat.div (Nat.mul (Nat.mul 5 d) d) (Nat.mul (Nat.mul 734 a) 100000000000000000000000000000000)))
def barF (f a : Nat) : Nat := barSq f a (Nat.sub 20000000000000000000000000000000000 (Nat.mul a f))
def termSq (e b : Nat) : Nat := Nat.div (Nat.mul (Nat.mul e b) b) 10000000000000000000000000000000000000000000000000000000000000000
def termF (l w h i : Nat) : Nat := termSq (bellLF (Nat.sub 1000 i)) (barF (trialF l w h i) (Nat.sub 999 i))
end

/-! ### Equality -/
theorem land_mask (x n : Nat) : x &&& (2^n-1) = x % 2^n := Nat.and_two_pow_sub_one_eq_mod x n
theorem ble_iff {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]
theorem beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]
theorem rec_ble {α : Type} (a b : Nat) (x y : α) : (Bool.rec y x (Nat.ble a b) : α) = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [if_pos h,ble_iff.mpr h]
  · rw [if_neg h,show Nat.ble a b = false from by rw [Bool.eq_false_iff]; exact fun k => h (ble_iff.mp k)]
theorem rec_beq {α : Type} (a b : Nat) (x y : α) : (Bool.rec y x (Nat.beq a b) : α) = if a = b then x else y := by
  by_cases h : a = b
  · rw [if_pos h,beq_iff.mpr h]
  · rw [if_neg h,show Nat.beq a b = false from by rw [Bool.eq_false_iff]; exact fun k => h (beq_iff.mp k)]
theorem dig_tab : ∀ k : Fin 1024, digF k.val = digit k.val := by decide +kernel
theorem dig_eq {k : Nat} (h : k < 1024) : digF k = digit k := dig_tab ⟨k,h⟩
theorem part_eq {n : Nat} (h : n < 4294967296) : partF n = partialE n := by
  have a₀ : Nat.land n 255 = n%256 := land_mask n 8
  have a₁ : Nat.land (Nat.shiftRight n 8) 255 = n/256%256 := by
    refine (land_mask (n>>>8) 8).trans ?_; rw [Nat.shiftRight_eq_div_pow]
  have a₂ : Nat.land (Nat.shiftRight n 16) 255 = n/65536%256 := by
    refine (land_mask (n>>>16) 8).trans ?_; rw [Nat.shiftRight_eq_div_pow]
  have a₃ : Nat.shiftRight n 24 = n/16777216 := by
    show n>>>24 = _; rw [Nat.shiftRight_eq_div_pow]
  unfold partF
  rw [a₀,a₁,a₂,a₃,dig_eq (by omega),dig_eq (k := Nat.add 256 (n/256%256)) (show 256+n/256%256 < 1024 by omega),
    dig_eq (k := Nat.add 512 (n/65536%256)) (show 512+n/65536%256 < 1024 by omega),
    dig_eq (k := Nat.add 768 (n/16777216)) (show 768+n/16777216 < 1024 by omega)]
  unfold partialE slot
  rw [show 256*0+n%256 = n%256 by omega]
  rfl
theorem lo_eq (n : Nat) : loF n = loE n := by
  unfold loF loE
  rw [rec_ble]
  by_cases h : n < 4294967296
  · rw [if_pos h,if_pos (by omega),part_eq h]
  · rw [if_neg h,if_neg (by omega)]
theorem hi_eq (n : Nat) : hiF n = hiE n := by
  unfold hiF hiE
  rw [rec_ble]
  by_cases h : n < 4294967296
  · rw [if_pos h,if_pos (by omega),part_eq h]; rfl
  · rw [if_neg h,if_neg (by omega)]; rfl
theorem pos_eq (n : Nat) : posF (loF n) = positiveExp n := by
  unfold posF positiveExp
  rw [rec_beq,lo_eq]
  rfl
theorem rat_eq (j i : Nat) : ratF (Nat.mul (Nat.mul 250 j) i) (Nat.add (Nat.mul 249750 j) (Nat.mul (Nat.mul 625 j) j)) = ratioHi j i := by
  unfold ratF ratioHi
  rw [rec_ble,pos_eq,hi_eq]
  have e : Nat.add (Nat.mul 249750 j) (Nat.mul (Nat.mul 625 j) j) = 250*j*999+625*j*j := by
    show 249750*j+625*j*j = _; omega
  rw [e]
  rfl
theorem min_eq (a b : Nat) : minF a b = min a b := by
  unfold minF; rw [rec_ble]; rfl
theorem up_eq (m w h i : Nat) : upF m w h i = upU m w h i := by
  unfold upF; rw [hi_eq]; rfl
theorem rate_eq (m l j cut : Nat) (f : Nat → Nat × Nat) (i : Nat) : rateF m l j cut f i = rate m l j cut f i := by
  unfold rateF rate
  rw [rec_ble,rat_eq,rat_eq,min_eq,up_eq]
  rfl
theorem bell_eq (i : Nat) : bellHF i = bellHi i := by unfold bellHF; rw [hi_eq]; rfl
theorem spread_eq (m l j cut : Nat) (f : Nat → Nat × Nat) (i : Nat) : spreadF m l j cut f i = spread m l j cut f i := by
  unfold spreadF spread bellNode
  rw [bell_eq,rate_eq,show Nat.add (Nat.sub 999 i) (Nat.sub i 1000) = max (999-i) (i-1000) by
    show (999-i)+(i-1000) = _; omega]
  rfl
theorem tot_eq (g h : Nat → Nat) (e : ∀ i, g i = h i) (s n : Nat) : totF g s n = blockTotal (fun i => h (s+i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold blockTotal; rw [← ih,← e]; rfl
/-- The two forms in which the segments are stated. -/
theorem portion_eq (m l j cut : Nat) (f : Nat → Nat × Nat) (s : Nat) :
    portion (spread m l j cut f) s = totF (spreadF m l j cut f) s 500 := (tot_eq _ _ (spread_eq m l j cut f) s 500).symm
theorem segment_eq (m l j cut : Nat) (f : Nat → Nat × Nat) (s n : Nat) :
    blockTotal (fun i => spread m l j cut f (s+i)) n = totF (spreadF m l j cut f) s n := (tot_eq _ _ (spread_eq m l j cut f) s n).symm
theorem trial_eq (l w h i : Nat) : trialF l w h i = trialLo l w h i := by
  unfold trialF trialLo
  rw [hi_eq,show Nat.mul (Nat.mul l w) 10000000000000000000000000000000000000000000000000000000000000000 = l*w*Q*Q by rw [Nat.mul_assoc (l*w) Q Q]; rfl]
  rfl
theorem term_eq (l w h i : Nat) : termF l w h i = blockTerm l w h i := by
  unfold termF blockTerm
  rw [trial_eq]
  unfold bellLF
  rw [lo_eq]
  rfl
theorem trials_eq (l w h n : Nat) : blockTotal (blockTerm l w h) n = totF (termF l w h) 0 n := by
  rw [tot_eq _ _ (term_eq l w h)]
  congr 1
  funext i
  rw [Nat.zero_add]
/-- `trialOK` from the fast test. -/
theorem trial_ok {l k w h : Nat} (e : Nat.ble (Nat.succ (Nat.mul (Nat.mul 2 (Nat.succ k)) 100000000000000000000000000000000)) (totF (termF l w h) 0 h) = true) :
    trialOK l k w h := by
  unfold trialOK
  rw [trials_eq]
  exact ble_iff.mp e
end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Fast
end

/- Source module: V14SavingPureCheckT029_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go26 : trialOK 55 22 25469371285705666560 625 := Fast.trial_ok (by decide +kernel)
theorem go27 : trialOK 55 22 19345824424687734784 635 := Fast.trial_ok (by decide +kernel)
theorem go28 : trialOK 55 22 14694548933794314240 645 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT032_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go29 : trialOK 55 22 11161569733475067904 655 := Fast.trial_ok (by decide +kernel)
theorem go30 : trialOK 55 22 2822086779957936640 705 := Fast.trial_ok (by decide +kernel)
theorem go31 : trialOK 55 22 104087499126013776 825 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT035_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go32 : trialOK 55 23 50022685082328965120 605 := Fast.trial_ok (by decide +kernel)
theorem go33 : trialOK 55 23 43054924052578582528 610 := Fast.trial_ok (by decide +kernel)
theorem go34 : trialOK 55 23 37057716556412862464 615 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT038_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go35 : trialOK 55 23 24227215390493036544 630 := Fast.trial_ok (by decide +kernel)
theorem go36 : trialOK 55 23 18402317433984514048 640 := Fast.trial_ok (by decide +kernel)
theorem go37 : trialOK 55 23 13977887325590984704 650 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT040_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go38 : trialOK 55 23 4652834501878842368 690 := Fast.trial_ok (by decide +kernel)
theorem go39 : trialOK 55 23 391596464850482432 780 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT043_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go40 : trialOK 55 24 30340292183584948224 625 := Fast.trial_ok (by decide +kernel)
theorem go41 : trialOK 55 24 7671227212295400448 675 := Fast.trial_ok (by decide +kernel)
theorem go42 : trialOK 55 24 4425913085519239168 695 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT044_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go43 : trialOK 55 24 1473258485130241792 735 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT047_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go44 : trialOK 56 22 53918659434933338112 595 := Fast.trial_ok (by decide +kernel)
theorem go45 : trialOK 56 22 46408220253809614848 600 := Fast.trial_ok (by decide +kernel)
theorem go46 : trialOK 56 22 39943925344143081472 605 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT050_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go47 : trialOK 56 22 26114131489484718080 620 := Fast.trial_ok (by decide +kernel)
theorem go48 : trialOK 56 22 22476641270411059200 625 := Fast.trial_ok (by decide +kernel)
theorem go49 : trialOK 56 22 14694548933794314240 640 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT053_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go50 : trialOK 56 23 51289015384148770816 600 := Fast.trial_ok (by decide +kernel)
theorem go51 : trialOK 56 23 44144864644128595968 605 := Fast.trial_ok (by decide +kernel)
theorem go52 : trialOK 56 23 37995837117410041856 610 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT056_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go53 : trialOK 56 23 32703320077895979008 615 := Fast.trial_ok (by decide +kernel)
theorem go54 : trialOK 56 23 21380442540361457664 630 := Fast.trial_ok (by decide +kernel)
theorem go55 : trialOK 56 23 13977887325590984704 645 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT057_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go56 : trialOK 56 23 1711682156414148096 720 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT060_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go57 : trialOK 56 24 56683128219292205056 600 := Fast.trial_ok (by decide +kernel)
theorem go58 : trialOK 56 24 48787620587079729152 605 := Fast.trial_ok (by decide +kernel)
theorem go59 : trialOK 56 24 41991894190096736256 610 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT063_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go60 : trialOK 56 24 36142758274618159104 615 := Fast.trial_ok (by decide +kernel)
theorem go61 : trialOK 56 24 31108360336966164480 620 := Fast.trial_ok (by decide +kernel)
theorem go62 : trialOK 56 24 26775213875526975488 625 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT066_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go63 : trialOK 56 24 17504825822210015232 640 := Fast.trial_ok (by decide +kernel)
theorem go64 : trialOK 56 24 1064469554491918080 740 := Fast.trial_ok (by decide +kernel)
theorem go65 : trialOK 56 24 262494960345978752 790 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT069_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go66 : trialOK 58 22 58118068441884729344 585 := Fast.trial_ok (by decide +kernel)
theorem go67 : trialOK 58 22 50022685082328965120 590 := Fast.trial_ok (by decide +kernel)
theorem go68 : trialOK 58 22 43054924052578582528 595 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT072_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go69 : trialOK 58 22 37057716556412862464 600 := Fast.trial_ok (by decide +kernel)
theorem go70 : trialOK 58 22 31895872228214026240 605 := Fast.trial_ok (by decide +kernel)
theorem go71 : trialOK 58 22 27453031641859588096 610 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT075_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go72 : trialOK 58 22 23629043311192395776 615 := Fast.trial_ok (by decide +kernel)
theorem go73 : trialOK 58 22 20337706053236371456 620 := Fast.trial_ok (by decide +kernel)
theorem go74 : trialOK 58 22 17504825822210015232 625 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT076_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go75 : trialOK 58 22 4106112036146022400 675 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT079_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go76 : trialOK 58 23 55283616797068148736 590 := Fast.trial_ok (by decide +kernel)
theorem go77 : trialOK 58 23 47583049942856073216 595 := Fast.trial_ok (by decide +kernel)
theorem go78 : trialOK 58 23 40955110628455178240 600 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT082_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go79 : trialOK 58 23 35250390393271361536 605 := Fast.trial_ok (by decide +kernel)
theorem go80 : trialOK 58 23 30340292183584948224 610 := Fast.trial_ok (by decide +kernel)
theorem go81 : trialOK 58 23 26114131489484718080 615 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT085_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go82 : trialOK 58 23 22476641270411059200 620 := Fast.trial_ok (by decide +kernel)
theorem go83 : trialOK 58 23 19345824424687734784 625 := Fast.trial_ok (by decide +kernel)
theorem go84 : trialOK 58 23 16651105392848910336 630 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT086_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go85 : trialOK 58 23 14331739227911286784 635 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT089_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go86 : trialOK 58 24 51289015384148770816 595 := Fast.trial_ok (by decide +kernel)
theorem go87 : trialOK 58 24 44144864644128595968 600 := Fast.trial_ok (by decide +kernel)
theorem go88 : trialOK 58 24 37995837117410041856 605 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT092_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go89 : trialOK 58 24 32703320077895979008 610 := Fast.trial_ok (by decide +kernel)
theorem go90 : trialOK 58 24 28148008446635126784 615 := Fast.trial_ok (by decide +kernel)
theorem go91 : trialOK 58 24 24227215390493036544 620 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT095_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go92 : trialOK 58 24 10099405938868031488 650 := Fast.trial_ok (by decide +kernel)
theorem go93 : trialOK 58 24 4891390428047022080 675 := Fast.trial_ok (by decide +kernel)
theorem go94 : trialOK 58 24 2369020560656247808 700 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT097_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go95 : trialOK 58 24 269140051904191616 775 := Fast.trial_ok (by decide +kernel)
theorem go96 : trialOK 58 24 63132259512745208 825 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT0_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go00 : trialOK 53 22 43054924052578582528 615 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT100_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go97 : trialOK 60 22 53918659434933338112 580 := Fast.trial_ok (by decide +kernel)
theorem go98 : trialOK 60 22 28860578672974147584 600 := Fast.trial_ok (by decide +kernel)
theorem go99 : trialOK 60 22 4106112036146022400 665 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT103_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go100 : trialOK 60 23 51289015384148770816 585 := Fast.trial_ok (by decide +kernel)
theorem go101 : trialOK 60 23 37057716556412862464 595 := Fast.trial_ok (by decide +kernel)
theorem go102 : trialOK 60 23 58570542540153120 810 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT106_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go103 : trialOK 60 24 47583049942856073216 590 := Fast.trial_ok (by decide +kernel)
theorem go104 : trialOK 60 24 35250390393271361536 600 := Fast.trial_ok (by decide +kernel)
theorem go105 : trialOK 60 24 30340292183584948224 605 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT109_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go106 : trialOK 60 24 13977887325590984704 630 := Fast.trial_ok (by decide +kernel)
theorem go107 : trialOK 60 24 7671227212295400448 650 := Fast.trial_ok (by decide +kernel)
theorem go108 : trialOK 60 24 3118888237495450112 680 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT111_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go109 : trialOK 60 24 1711682156414148096 700 := Fast.trial_ok (by decide +kernel)
theorem go110 : trialOK 60 24 808541399613594112 725 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT114_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go111 : trialOK 62 22 51289015384148770816 575 := Fast.trial_ok (by decide +kernel)
theorem go112 : trialOK 62 22 43054924052578582528 580 := Fast.trial_ok (by decide +kernel)
theorem go113 : trialOK 62 22 26775213875526975488 595 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureCheckT116_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem go114 : trialOK 62 22 16651105392848910336 610 := Fast.trial_ok (by decide +kernel)
theorem go115 : trialOK 62 22 7671227212295400448 635 := Fast.trial_ok (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate00_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick0 (i : Nat) : Nat × Nat := if 700 ≤ i then (700, 4425913085519239168) else if 650 ≤ i then (650, 16651105392848910336) else if 635 ≤ i then (635, 24840530268079804416) else if 625 ≤ i then (625, 32703320077895979008) else (615, 43054924052578582528)

theorem seg0_0 : portion (spread 53 1201707570599881472 26 618 pick0) 0 = 1481626851387267781571257936459855234951741732782143153355377719 := (Fast.portion_eq 53 1201707570599881472 26 618 pick0 0).trans (by decide +kernel)
theorem seg0_1 : portion (spread 53 1201707570599881472 26 618 pick0) 500 = 55272547686883854622110126815652904651634727192139109679500675686 := (Fast.portion_eq 53 1201707570599881472 26 618 pick0 500).trans (by decide +kernel)
theorem seg0_2 : portion (spread 53 1201707570599881472 26 618 pick0) 1000 = 5711064570294540095999765473931153741945369917271555977414239 := (Fast.portion_eq 53 1201707570599881472 26 618 pick0 1000).trans (by decide +kernel)
theorem seg0_3 : portion (spread 53 1201707570599881472 26 618 pick0) 1500 = 307163304205413067971947902048659744309076141347012846 := (Fast.portion_eq 53 1201707570599881472 26 618 pick0 1500).trans (by decide +kernel)
theorem bill0 : Priced 53 1201707570599881472 130882383020095440 26 618 pick0 :=
  priced_join (by decide +kernel) seg0_0 seg0_1 seg0_2 seg0_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate02_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick1 (i : Nat) : Nat × Nat := if 720 ≤ i then (720, 2197843394126854912) else if 670 ≤ i then (670, 8478017220981061632) else if 645 ≤ i then (645, 16651105392848910336) else if 635 ≤ i then (635, 21921691020137619456) else if 625 ≤ i then (625, 28860578672974147584) else if 615 ≤ i then (615, 37995837117410041856) else (610, 44144864644128595968)

theorem seg2_0 : portion (spread 54 1322327604944745472 24 611 pick1) 0 = 1631613036564051143779395257372405251347628211470152354946470074 := (Fast.portion_eq 54 1322327604944745472 24 611 pick1 0).trans (by decide +kernel)
theorem seg2_1 : portion (spread 54 1322327604944745472 24 611 pick1) 500 = 51637324622780978060352005727396302100024697836135499875250973096 := (Fast.portion_eq 54 1322327604944745472 24 611 pick1 500).trans (by decide +kernel)
theorem seg2_2 : portion (spread 54 1322327604944745472 24 611 pick1) 1000 = 3850766790746054762193394870014640789821830759200503871598911 := (Fast.portion_eq 54 1322327604944745472 24 611 pick1 1000).trans (by decide +kernel)
theorem seg2_3 : portion (spread 54 1322327604944745472 24 611 pick1) 1500 = 162141777257464917444401078034410670848875758680679589 := (Fast.portion_eq 54 1322327604944745472 24 611 pick1 1500).trans (by decide +kernel)
theorem bill2 : Priced 54 1322327604944745472 122841453787050752 24 611 pick1 :=
  priced_join (by decide +kernel) seg2_0 seg2_1 seg2_2 seg2_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate07_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick2 (i : Nat) : Nat × Nat := if 790 ≤ i then (790, 363301069534347584) else if 715 ≤ i then (715, 2752409209097459200) else if 640 ≤ i then (640, 20852557533163589632) else if 630 ≤ i then (630, 27453031641859588096) else if 620 ≤ i then (620, 36142758274618159104) else (615, 41991894190096736256)

theorem seg7_0 : portion (spread 54 1191595923503870464 26 617 pick2) 0 = 1496526666306299428904001259983661572534281442716289506861791009 := (Fast.portion_eq 54 1191595923503870464 26 617 pick2 0).trans (by decide +kernel)
theorem seg7_1 : portion (spread 54 1191595923503870464 26 617 pick2) 500 = 54865714412121279658005243669541726059337580408357377657986256130 := (Fast.portion_eq 54 1191595923503870464 26 617 pick2 500).trans (by decide +kernel)
theorem seg7_2 : portion (spread 54 1191595923503870464 26 617 pick2) 1000 = 4584561779352439853151756821874328087054502966139407708897211 := (Fast.portion_eq 54 1191595923503870464 26 617 pick2 1000).trans (by decide +kernel)
theorem seg7_3 : portion (spread 54 1191595923503870464 26 617 pick2) 1500 = 193038606587045425871342422544025512691541881121853815 := (Fast.portion_eq 54 1191595923503870464 26 617 pick2 1500).trans (by decide +kernel)
theorem bill7 : Priced 54 1191595923503870464 129976048451867696 26 617 pick2 :=
  priced_join (by decide +kernel) seg7_0 seg7_1 seg7_2 seg7_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate10_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick3 (i : Nat) : Nat × Nat := if 745 ≤ i then (745, 1333059403784853248) else if 720 ≤ i then (720, 2618172627960553472) else if 645 ≤ i then (645, 19835566301641867264) else if 635 ≤ i then (635, 26114131489484718080) else (625, 34380055153422811136)

theorem seg10_0 : portion (spread 54 918552259682727040 31 630 pick3) 0 = 1171614913254538448239327728162481064358459902921657243448328995 := (Fast.portion_eq 54 918552259682727040 31 630 pick3 0).trans (by decide +kernel)
theorem seg10_1 : portion (spread 54 918552259682727040 31 630 pick3) 500 = 56877223613832114565922866586982693763978042706184462228141127794 := (Fast.portion_eq 54 918552259682727040 31 630 pick3 500).trans (by decide +kernel)
theorem seg10_2 : portion (spread 54 918552259682727040 31 630 pick3) 1000 = 6016159072734883533334737880641835355555552130008995358095509 := (Fast.portion_eq 54 918552259682727040 31 630 pick3 1000).trans (by decide +kernel)
theorem seg10_3 : portion (spread 54 918552259682727040 31 630 pick3) 1500 = 253316257941118761857394535051037558891995158160820675 := (Fast.portion_eq 54 918552259682727040 31 630 pick3 1500).trans (by decide +kernel)
theorem bill10 : Priced 54 918552259682727040 133868954887821152 31 630 pick3 :=
  priced_join (by decide +kernel) seg10_0 seg10_1 seg10_2 seg10_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate11_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick4 (i : Nat) : Nat × Nat := if 825 ≤ i then (825, 104087499126013776) else if 705 ≤ i then (705, 2822086779957936640) else if 655 ≤ i then (655, 11161569733475067904) else if 645 ≤ i then (645, 14694548933794314240) else if 635 ≤ i then (635, 19345824424687734784) else if 625 ≤ i then (625, 25469371285705666560) else if 610 ≤ i then (610, 38957706313461530624) else if 605 ≤ i then (605, 45262397213133307904) else (600, 52587402990182850560)

theorem seg11_0 : portion (spread 55 1535288821737794304 21 601 pick4) 0 = 1851397942938177778767922120324125709728236356068570462318773358 := (Fast.portion_eq 55 1535288821737794304 21 601 pick4 0).trans (by decide +kernel)
theorem seg11_1 : portion (spread 55 1535288821737794304 21 601 pick4) 500 = 47837163355218482309034337691363637351431622981591585603984484209 := (Fast.portion_eq 55 1535288821737794304 21 601 pick4 500).trans (by decide +kernel)
theorem seg11_2 : portion (spread 55 1535288821737794304 21 601 pick4) 1000 = 2474652864322384708406410121542299659660111835507156567886474 := (Fast.portion_eq 55 1535288821737794304 21 601 pick4 1000).trans (by decide +kernel)
theorem seg11_3 : portion (spread 55 1535288821737794304 21 601 pick4) 1500 = 81563404930353340579384304474844292320961737238270518 := (Fast.portion_eq 55 1535288821737794304 21 601 pick4 1500).trans (by decide +kernel)
theorem bill11 : Priced 55 1535288821737794304 114582149004672448 21 601 pick4 :=
  priced_join (by decide +kernel) seg11_0 seg11_1 seg11_2 seg11_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate19_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick5 (i : Nat) : Nat × Nat := if 780 ≤ i then (780, 391596464850482432) else if 690 ≤ i then (690, 4652834501878842368) else if 650 ≤ i then (650, 13977887325590984704) else if 640 ≤ i then (640, 18402317433984514048) else if 630 ≤ i then (630, 24227215390493036544) else if 615 ≤ i then (615, 37057716556412862464) else if 610 ≤ i then (610, 43054924052578582528) else (605, 50022685082328965120)

theorem seg19_0 : portion (spread 55 1382603783206339840 23 607 pick5) 0 = 1717869262511382170219667479740049911385022465273134037622527253 := (Fast.portion_eq 55 1382603783206339840 23 607 pick5 0).trans (by decide +kernel)
theorem seg19_1 : portion (spread 55 1382603783206339840 23 607 pick5) 500 = 51392170988767898131218202085304985408344284325498885542037468595 := (Fast.portion_eq 55 1382603783206339840 23 607 pick5 500).trans (by decide +kernel)
theorem seg19_2 : portion (spread 55 1382603783206339840 23 607 pick5) 1000 = 2971013274866199160880975412909462058979730139515146191787559 := (Fast.portion_eq 55 1382603783206339840 23 607 pick5 1000).trans (by decide +kernel)
theorem seg19_3 : portion (spread 55 1382603783206339840 23 607 pick5) 1500 = 97923002559321154969138587833849455607707031834890181 := (Fast.portion_eq 55 1382603783206339840 23 607 pick5 1500).trans (by decide +kernel)
theorem bill19 : Priced 55 1382603783206339840 122472917443460272 23 607 pick5 :=
  priced_join (by decide +kernel) seg19_0 seg19_1 seg19_2 seg19_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate25_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick6 (i : Nat) : Nat × Nat := if 735 ≤ i then (735, 1473258485130241792) else if 695 ≤ i then (695, 4425913085519239168) else if 675 ≤ i then (675, 7671227212295400448) else (625, 30340292183584948224)

theorem seg25_0 : portion (spread 55 909344308607899392 31 627 pick6) 0 = 1181877603908782977919123968210795204313654703869934014046784976 := (Fast.portion_eq 55 909344308607899392 31 627 pick6 0).trans (by decide +kernel)
theorem seg25_1 : portion (spread 55 909344308607899392 31 627 pick6) 500 = 53427396290083992964726504234868157017161530438284123584532658193 := (Fast.portion_eq 55 909344308607899392 31 627 pick6 500).trans (by decide +kernel)
theorem seg25_2 : portion (spread 55 909344308607899392 31 627 pick6) 1000 = 4446125874729259831992247251404396942907529764437546561336960 := (Fast.portion_eq 55 909344308607899392 31 627 pick6 1000).trans (by decide +kernel)
theorem seg25_3 : portion (spread 55 909344308607899392 31 627 pick6) 1500 = 146541037719089947647503898366475222673302737115612426 := (Fast.portion_eq 55 909344308607899392 31 627 pick6 1500).trans (by decide +kernel)
theorem bill25 : Priced 55 909344308607899392 125934238573091376 31 627 pick6 :=
  priced_join (by decide +kernel) seg25_0 seg25_1 seg25_2 seg25_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate26_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick7 (i : Nat) : Nat × Nat := if 640 ≤ i then (640, 14694548933794314240) else if 625 ≤ i then (625, 22476641270411059200) else if 620 ≤ i then (620, 26114131489484718080) else if 605 ≤ i then (605, 39943925344143081472) else if 600 ≤ i then (600, 46408220253809614848) else (595, 53918659434933338112)

theorem seg26_0 : portion (spread 56 1607360706023186944 20 596 pick7) 0 = 1939209270306607355094207665881895954587311260445684845422370108 := (Fast.portion_eq 56 1607360706023186944 20 596 pick7 0).trans (by decide +kernel)
theorem seg26_1 : portion (spread 56 1607360706023186944 20 596 pick7) 500 = 44531518161495504239078334625046754456634668836768057631553996805 := (Fast.portion_eq 56 1607360706023186944 20 596 pick7 500).trans (by decide +kernel)
theorem seg26_2 : portion (spread 56 1607360706023186944 20 596 pick7) 1000 = 1712775625406972547212533533457632702013121353177099392219851 := (Fast.portion_eq 56 1607360706023186944 20 596 pick7 1000).trans (by decide +kernel)
theorem seg26_3 : portion (spread 56 1607360706023186944 20 596 pick7) 1500 = 44182988150210535601482380119388473080846549384207374 := (Fast.portion_eq 56 1607360706023186944 20 596 pick7 1500).trans (by decide +kernel)
theorem bill26 : Priced 56 1607360706023186944 107160457217900352 20 596 pick7 :=
  priced_join (by decide +kernel) seg26_0 seg26_1 seg26_2 seg26_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate35_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick8 (i : Nat) : Nat × Nat := if 720 ≤ i then (720, 1711682156414148096) else if 645 ≤ i then (645, 13977887325590984704) else if 630 ≤ i then (630, 21380442540361457664) else if 615 ≤ i then (615, 32703320077895979008) else if 610 ≤ i then (610, 37995837117410041856) else if 605 ≤ i then (605, 44144864644128595968) else (600, 51289015384148770816)

theorem seg35_0 : portion (spread 56 1524846151676916480 21 600 pick8) 0 = 1873993564609171894069959257591646760410042211099976473661582438 := (Fast.portion_eq 56 1524846151676916480 21 600 pick8 0).trans (by decide +kernel)
theorem seg35_1 : portion (spread 56 1524846151676916480 21 600 pick8) 500 = 47686967520945582804499062377648014962059166099838650677056150643 := (Fast.portion_eq 56 1524846151676916480 21 600 pick8 500).trans (by decide +kernel)
theorem seg35_2 : portion (spread 56 1524846151676916480 21 600 pick8) 1000 = 1971985970736239597111512896233947311846211426545221532698944 := (Fast.portion_eq 56 1524846151676916480 21 600 pick8 1000).trans (by decide +kernel)
theorem seg35_3 : portion (spread 56 1524846151676916480 21 600 pick8) 1500 = 50869547735542327098964389449425445100181624767290585 := (Fast.portion_eq 56 1524846151676916480 21 600 pick8 1500).trans (by decide +kernel)
theorem bill35 : Priced 56 1524846151676916480 114286763875839808 21 600 pick8 :=
  priced_join (by decide +kernel) seg35_0 seg35_1 seg35_2 seg35_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate42_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick9 (i : Nat) : Nat × Nat := if 790 ≤ i then (790, 262494960345978752) else if 740 ≤ i then (740, 1064469554491918080) else if 640 ≤ i then (640, 17504825822210015232) else if 625 ≤ i then (625, 26775213875526975488) else if 620 ≤ i then (620, 31108360336966164480) else if 615 ≤ i then (615, 36142758274618159104) else if 610 ≤ i then (610, 41991894190096736256) else if 605 ≤ i then (605, 48787620587079729152) else (600, 56683128219292205056)

theorem seg42_0 : portion (spread 56 1446567517526958336 22 604 pick9) 0 = 1806543641615404528391645060162055011346819177684030229691502554 := (Fast.portion_eq 56 1446567517526958336 22 604 pick9 0).trans (by decide +kernel)
theorem seg42_1 : portion (spread 56 1446567517526958336 22 604 pick9) 500 = 50855194454540244264310298409978601082984645095317381582855346546 := (Fast.portion_eq 56 1446567517526958336 22 604 pick9 500).trans (by decide +kernel)
theorem seg42_2 : portion (spread 56 1446567517526958336 22 604 pick9) 1000 = 2253968542318757755724544770354665890615772097409217286096921 := (Fast.portion_eq 56 1446567517526958336 22 604 pick9 1000).trans (by decide +kernel)
theorem seg42_3 : portion (spread 56 1446567517526958336 22 604 pick9) 1500 = 58143518446499349169878504469532707234775011887464651 := (Fast.portion_eq 56 1446567517526958336 22 604 pick9 1500).trans (by decide +kernel)
theorem bill42 : Priced 56 1446567517526958336 121437434368646944 22 604 pick9 :=
  priced_join (by decide +kernel) seg42_0 seg42_1 seg42_2 seg42_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate46_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick10 (i : Nat) : Nat × Nat := if 675 ≤ i then (675, 4106112036146022400) else if 625 ≤ i then (625, 17504825822210015232) else if 620 ≤ i then (620, 20337706053236371456) else if 615 ≤ i then (615, 23629043311192395776) else if 610 ≤ i then (610, 27453031641859588096) else if 605 ≤ i then (605, 31895872228214026240) else if 600 ≤ i then (600, 37057716556412862464) else if 595 ≤ i then (595, 43054924052578582528) else if 590 ≤ i then (590, 50022685082328965120) else (585, 58118068441884729344)

theorem seg46_0 : portion (spread 58 1673543978743014656 19 588 pick10) 0 = 2055274136442861277647261013577980629586438348691529510447309899 := (Fast.portion_eq 58 1673543978743014656 19 588 pick10 0).trans (by decide +kernel)
theorem seg46_1 : portion (spread 58 1673543978743014656 19 588 pick10) 500 = 39371306272872531756176426455442600915532641300365345456063098924 := (Fast.portion_eq 58 1673543978743014656 19 588 pick10 500).trans (by decide +kernel)
theorem seg46_2 : portion (spread 58 1673543978743014656 19 588 pick10) 1000 = 874280935970629733541857596774949096179823576276521526120726 := (Fast.portion_eq 58 1673543978743014656 19 588 pick10 1000).trans (by decide +kernel)
theorem seg46_3 : portion (spread 58 1673543978743014656 19 588 pick10) 1500 = 13809684181123671660613803791155836453299289536736310 := (Fast.portion_eq 58 1673543978743014656 19 588 pick10 1500).trans (by decide +kernel)
theorem bill46 : Priced 58 1673543978743014656 95527397338915472 19 588 pick10 :=
  priced_join (by decide +kernel) seg46_0 seg46_1 seg46_2 seg46_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate54_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick11 (i : Nat) : Nat × Nat := if 635 ≤ i then (635, 14331739227911286784) else if 630 ≤ i then (630, 16651105392848910336) else if 625 ≤ i then (625, 19345824424687734784) else if 620 ≤ i then (620, 22476641270411059200) else if 615 ≤ i then (615, 26114131489484718080) else if 610 ≤ i then (610, 30340292183584948224) else if 605 ≤ i then (605, 35250390393271361536) else if 600 ≤ i then (600, 40955110628455178240) else if 595 ≤ i then (595, 47583049942856073216) else (590, 55283616797068148736)

theorem seg54_0 : portion (spread 58 1586600252171068416 20 592 pick11) 0 = 1989889549130144236217336863439561551402158283495924096362503894 := (Fast.portion_eq 58 1586600252171068416 20 592 pick11 0).trans (by decide +kernel)
theorem seg54_1 : portion (spread 58 1586600252171068416 20 592 pick11) 500 = 42336560606221932155973546284645058410034902696167999764263241265 := (Fast.portion_eq 58 1586600252171068416 20 592 pick11 500).trans (by decide +kernel)
theorem seg54_2 : portion (spread 58 1586600252171068416 20 592 pick11) 1000 = 1009049439396963268664952064541239192556156198853152600821031 := (Fast.portion_eq 58 1586600252171068416 20 592 pick11 1000).trans (by decide +kernel)
theorem seg54_3 : portion (spread 58 1586600252171068416 20 592 pick11) 1500 = 15938405640231153550552544225601568217092750734104926 := (Fast.portion_eq 58 1586600252171068416 20 592 pick11 1500).trans (by decide +kernel)
theorem bill54 : Priced 58 1586600252171068416 102214467767643216 20 592 pick11 :=
  priced_join (by decide +kernel) seg54_0 seg54_1 seg54_2 seg54_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate59_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick12 (i : Nat) : Nat × Nat := if 825 ≤ i then (825, 63132259512745208) else if 775 ≤ i then (775, 269140051904191616) else if 700 ≤ i then (700, 2369020560656247808) else if 675 ≤ i then (675, 4891390428047022080) else if 650 ≤ i then (650, 10099405938868031488) else if 620 ≤ i then (620, 24227215390493036544) else if 615 ≤ i then (615, 28148008446635126784) else if 610 ≤ i then (610, 32703320077895979008) else if 605 ≤ i then (605, 37995837117410041856) else if 600 ≤ i then (600, 44144864644128595968) else (595, 51289015384148770816)

theorem seg59_0 : portion (spread 58 1504173414122322688 21 595 pick12) 0 = 1921490423105635335302212524235393755676559452626074523880728484 := (Fast.portion_eq 58 1504173414122322688 21 595 pick12 0).trans (by decide +kernel)
theorem seg59_1 : portion (spread 58 1504173414122322688 21 595 pick12) 500 = 44968798320352107024889445608577548774333154319704792864612047851 := (Fast.portion_eq 58 1504173414122322688 21 595 pick12 500).trans (by decide +kernel)
theorem seg59_2 : portion (spread 58 1504173414122322688 21 595 pick12) 1000 = 1155881955507659279357815445024056277696878103170980514891988 := (Fast.portion_eq 58 1504173414122322688 21 595 pick12 1000).trans (by decide +kernel)
theorem seg59_3 : portion (spread 58 1504173414122322688 21 595 pick12) 1500 = 18257679647787308400778977903401933191683053825431508 := (Fast.portion_eq 58 1504173414122322688 21 595 pick12 1500).trans (by decide +kernel)
theorem bill59 : Priced 58 1504173414122322688 108126730917801776 21 595 pick12 :=
  priced_join (by decide +kernel) seg59_0 seg59_1 seg59_2 seg59_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate62_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick13 (i : Nat) : Nat × Nat := if 665 ≤ i then (665, 4106112036146022400) else if 600 ≤ i then (600, 28860578672974147584) else (580, 53918659434933338112)

theorem seg62_0 : portion (spread 60 1744719016845156352 18 580 pick13) 0 = 2178097252545060284702783649407040453541633036753054746152388286 := (Fast.portion_eq 60 1744719016845156352 18 580 pick13 0).trans (by decide +kernel)
theorem seg62_1 : portion (spread 60 1744719016845156352 18 580 pick13) 500 = 34767195499618314823879003375353474896230963747968022915426562948 := (Fast.portion_eq 60 1744719016845156352 18 580 pick13 500).trans (by decide +kernel)
theorem seg62_2 : portion (spread 60 1744719016845156352 18 580 pick13) 1000 = 442842790304528483483651833504037409666250786586065590177939 := (Fast.portion_eq 60 1744719016845156352 18 580 pick13 1000).trans (by decide +kernel)
theorem seg62_3 : portion (spread 60 1744719016845156352 18 580 pick13) 1500 = 4281045465742182181330703431475033250195504420411377 := (Fast.portion_eq 60 1744719016845156352 18 580 pick13 1500).trans (by decide +kernel)
theorem bill62 : Priced 60 1744719016845156352 85193141401272512 18 580 pick13 :=
  priced_join (by decide +kernel) seg62_0 seg62_1 seg62_2 seg62_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate67_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick14 (i : Nat) : Nat × Nat := if 810 ≤ i then (810, 58570542540153120) else if 595 ≤ i then (595, 37057716556412862464) else (585, 51289015384148770816)

theorem seg67_0 : portion (spread 60 1566107937537272832 20 587 pick14) 0 = 2044200193352906051558729551206324964830313453332141526351299774 := (Fast.portion_eq 60 1566107937537272832 20 587 pick14 0).trans (by decide +kernel)
theorem seg67_1 : portion (spread 60 1566107937537272832 20 587 pick14) 500 = 37937073821368571707379751494909364897233382264751307777154141875 := (Fast.portion_eq 60 1566107937537272832 20 587 pick14 500).trans (by decide +kernel)
theorem seg67_2 : portion (spread 60 1566107937537272832 20 587 pick14) 1000 = 545980845745518093910123719559836136258145149899964906026800 := (Fast.portion_eq 60 1566107937537272832 20 587 pick14 1000).trans (by decide +kernel)
theorem seg67_3 : portion (spread 60 1566107937537272832 20 587 pick14) 1500 = 5278097888762796265775665584845732946285872718658652 := (Fast.portion_eq 60 1566107937537272832 20 587 pick14 1500).trans (by decide +kernel)
theorem bill67 : Priced 60 1566107937537272832 92194105976162240 20 587 pick14 :=
  priced_join (by decide +kernel) seg67_0 seg67_1 seg67_2 seg67_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate70_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick15 (i : Nat) : Nat × Nat := if 725 ≤ i then (725, 808541399613594112) else if 700 ≤ i then (700, 1711682156414148096) else if 680 ≤ i then (680, 3118888237495450112) else if 650 ≤ i then (650, 7671227212295400448) else if 630 ≤ i then (630, 13977887325590984704) else if 605 ≤ i then (605, 30340292183584948224) else if 600 ≤ i then (600, 35250390393271361536) else (590, 47583049942856073216)

theorem seg70_0 : portion (spread 60 1483780942270015744 21 590 pick15) 0 = 1972336515363606252919797878275295204449786049624415674577965492 := (Fast.portion_eq 60 1483780942270015744 21 590 pick15 0).trans (by decide +kernel)
theorem seg70_1 : portion (spread 60 1483780942270015744 21 590 pick15) 500 = 40389559936308197607317434324960331044702101987723017974257936243 := (Fast.portion_eq 60 1483780942270015744 21 590 pick15 500).trans (by decide +kernel)
theorem seg70_2 : portion (spread 60 1483780942270015744 21 590 pick15) 1000 = 619165409961376068263361288070311737793216818232439288593420 := (Fast.portion_eq 60 1483780942270015744 21 590 pick15 1000).trans (by decide +kernel)
theorem seg70_3 : portion (spread 60 1483780942270015744 21 590 pick15) 1500 = 5985584238140630902916153692833630889358823100220459 := (Fast.portion_eq 60 1483780942270015744 21 590 pick15 1500).trans (by decide +kernel)
theorem bill70 : Priced 60 1483780942270015744 97683731624266064 21 590 pick15 :=
  priced_join (by decide +kernel) seg70_0 seg70_1 seg70_2 seg70_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end

/- Source module: V14SavingPureZRate71_F -/
@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option Elab.async false
def pick16 (i : Nat) : Nat × Nat := if 635 ≤ i then (635, 7671227212295400448) else if 610 ≤ i then (610, 16651105392848910336) else if 595 ≤ i then (595, 26775213875526975488) else if 580 ≤ i then (580, 43054924052578582528) else (575, 51289015384148770816)

theorem seg71_0 : portion (spread 62 1724424757273088768 18 575 pick16) 0 = 2244284845603937152022607130761298867665361524426474999134978019 := (Fast.portion_eq 62 1724424757273088768 18 575 pick16 0).trans (by decide +kernel)
theorem seg71_1 : portion (spread 62 1724424757273088768 18 575 pick16) 500 = 31183121074357048865456534463613775258236607965923691992681112343 := (Fast.portion_eq 62 1724424757273088768 18 575 pick16 500).trans (by decide +kernel)
theorem seg71_2 : portion (spread 62 1724424757273088768 18 575 pick16) 1000 = 233713631849206852426120152939361975838030664358298901088409 := (Fast.portion_eq 62 1724424757273088768 18 575 pick16 1000).trans (by decide +kernel)
theorem seg71_3 : portion (spread 62 1724424757273088768 18 575 pick16) 1500 = 1382155181071756213088805568629265102409419727917084 := (Fast.portion_eq 62 1724424757273088768 18 575 pick16 1500).trans (by decide +kernel)
theorem bill71 : Priced 62 1724424757273088768 77080964423233152 18 575 pick16 :=
  priced_join (by decide +kernel) seg71_0 seg71_1 seg71_2 seg71_3 (by decide +kernel)

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
end
