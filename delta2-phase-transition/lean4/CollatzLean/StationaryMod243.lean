import CollatzLean.StationaryMod81
import CollatzLean.ProfiniteStationarySynthesis

namespace CollatzLean

/-!
# Phase 23C: Exact 162-State `(ℤ/243ℤ)ˣ` Stationary Eigenvector & 5-Level Projective Tower

Extends Phase 16C (StationaryMod81.lean) and Phase 22E (ProfiniteStationarySynthesis.lean)
to the 5th level (3^5 = 243, φ(243) = 162) of the 3-adic Syracuse Markov tower
(ℤ/243ℤ)ˣ ↠ (ℤ/81ℤ)ˣ ↠ (ℤ/27ℤ)ˣ ↠ (ℤ/9ℤ)ˣ:

1. **uniform_not_stationary_mod_243:**
   Proves uniform Haar measure [1, ..., 1] fails stationarity for syracMatrixMod3Pow 5.
2. **stationary_eigenvector_mod_243:**
   Certifies the exact primitive positive 162-entry integer left-eigenvector π_243 of
   syracMatrixMod3Pow 5 with eigenvalue / row sum **2^162 - 1**:
   sumInt stationaryMod243 = 5846006549323611672814739330865132078623730171903.
3. **stationary_projective_compat_243_to_81, _27, _9:**
   Proves exact projective coherence across four consecutive 3-adic levels (243 → 81 → 27 → 9).
4. **mod243_converges_to_stationary:**
   Geometric ℓ¹ total-variation decay of every equal-mass distribution on (ℤ/243ℤ)ˣ toward
   stationaryMod243 via universal_mod3pow_exponential_tv_decay.
-/

/-- Exact 162-entry stationary left-eigenvector on (ℤ/243ℤ)ˣ (total mass 2^162 - 1). -/
def stationaryMod243 : List Int :=
  [
   23198817720644224654402124403023379322711425152, 46397635441288449308804248806046758645422850304, 25845694181206118792438128504508793520590874976, 28382095077669296081833821344197632946719111520,
   7690983712419343252105768521904193461120252448, 51691388362412237584876257009017587041181749952, 56764190155338592163667642688395265893438223040, 24443034881360202108185014136494812261477784288,
   37986388481770081158767524916556164960851143968, 15381967424838686504211537043808386922240504896, 5686443633246307381727189531378426932831573664, 43981971036920635902575973298415245825662907552,
   28416593584158938992312684172911660600597579616, 113528380310677184327335285376790531786876446080, 22382083821933396426645134252352399161577065888, 6516866056766615085238027370145573899121397792,
   3205467623666441519534572613114226707868668384, 75972776963540162317535049833112329921702287936, 30763934849677373008423074087616773844481009792, 32802759184006319596048772219486020499532214528,
   11916458972380009488375523806472794589621742144, 11372887266492614763454379062756853865663147328, 4100344898000789949506096527435752562441526816, 13212310051799257783960424469024250779616328416,
   21834883238553580416037545682799267148046339040, 56833187168317877984625368345823321201195159232, 32135963796168966271132234559649884988007826168, 14659111216377014862206100247379527783598196832,
   10010522674724116787896208596647683604321563456, 44764167643866792853290268504704798323154131776, 13033732113533230170476054740291147798242795584, 48445123534691789857401884525747514609982976896,
   22098587015615896906755284901201588608212759736, 6410935247332883039069145226228453415737336768, 4169137258426727425813590806539703903865114104, 26902649239775046119043856602709181244831250552,
   13300208695335344114768853227661219917467747136, 61527869699354746016846148175233547688962019584, 7525057817943342630796426719768304818308716448, 27249034146142708717986480374391103364275787104,
   5799704430161056163600531100755844830677856288, 23832917944760018976751047612945589179243484288, 22745774532985229526908758125513707731326294656, 35419576032124700922650324446267998243798708448,
   27299721731002028854317396946027889659194184424, 8200689796001579899012193054871505124883053632, 5458720809638395104009386420699816787011584760, 81609064663366008161194861102306569879576316216,
   10396164682608458879541529727829252647907987872, 43669766477107160832075091365598534296092678080, 99146259199118431828925457261845708357201390312, 8854894008031175230662581111566999560949677112,
   2599041170652114719885382431957313161976996968, 64271927592337932542264469119299769976015652336, 29318222432754029724412200494759055567196393664, 28865073095945050892712088419604577760694013632,
   11256945967868087738749225896487320823271563904, 20021045349448233575792417193295367208643126912, 5856181906146642971092489699996388844715400576, 31788139002193260835360306369005103241183191552,
   98586385328921276260798171898327493988339375616, 26067464227066460340952109480582295596485591168, 57828005788522273447323857385057907186703804528, 25913640644442043133053271597473286111085699328,
   6055640441836473732175235565718439326247872112, 44197174031231793813510569802403177216425519472, 12821870494665766078138290452456906831474673536, 80084181397792934303169668773181468834572507648,
   56247176962129270971081446990958611486642717792, 8338274516853454851627181613079407807730228208, 4210499117811147872712535773458792187170864864, 198212805109786095554893907784634212876380234992,
   23424727624586571884369958799985555378861602304, 26600417390670688229537706455322439834935494272, 11391158669406763687267888700483793861870764912, 15487975279470314995016817826037111448679491952,
   3033622100863741863737696079325593433390644272, 15050115635886685261592853439536609636617432896, 54498068292285417435972960748782206728551574208, 33683992942489182981700286187670337497366918912,
   132049709407130204450159969664352586690991447029, 11599408860322112327201062201511689661355712576, 14191047538834648040916910672098816473359555760, 70795068557580451451223253368536820500814951856,
   12221517440680101054092507068247406130738892144, 45491549065970459053817516251027415462652589312, 21990985518460317951287986649207622912831453776, 14208296792079469496156342086455830300298789808,
   3258433028383307542619013685072786949560698896, 54599443462004057708634793892055779318388368848, 16401379592003159798024386109743010249766107264, 103654562577768172532213086389893144444342797312,
   6606155025899628891980212234512125389808164208, 10917441619276790208018772841399633574023169520, 7329555608188507431103050123689763891799098416, 31509247278149066183672998318961067163539284416,
   24222561767345894928700942262873757304991488448, 20792329365216917759083059455658505295815975744, 13451324619887523059521928301354590622415625276, 6650104347667672057384426613830609958733873568,
   13624517073071354358993240187195551682137893552, 198292518398236863657850914523691416714402780624, 17709788016062350461325162223133999121899354224, 70663258396927460988827802436803655278910722016,
   40804532331683004080597430551153284939788158108, 5198082341304229439770764863914626323953993936, 4427447004015587615331290555783499780474838556, 196220317410511459743481027409909835166733564476,
   14432536547972525446356044209802288880347006816, 58636444865508059448824400989518111134392787328, 15894069501096630417680153184502551620591595776, 49293192664460638130399085949163746994169687808,
   12956820322221021566526635798736643055542849664, 22513891935736175477498451792974641646543127808, 40042090698896467151584834386590734417286253824, 33353098067413819406508726452317631230920912832,
   99106402554893047777446953892317106438190117496, 11712363812293285942184979399992777689430801152, 7743987639735157497508408913018555724339745976, 59597271600501167493169965758866532897451034744,
   16841996471244591490850143093835168748683459456, 197172770657842552521596343796654987976678751232, 35397534278790225725611626684268410250407475928, 6110758720340050527046253534123703065369446072,
   7104148396039734748078171043227915150149394904, 115656011577044546894647714770115814373407609056, 51827281288884086266106543194946572222171398656, 24268976806909934909901568634604747467125154176,
   15754623639074533091836499159480533581769642208, 12111280883672947464350471131436878652495744224, 3325052173833836028692213306915304979366936784, 21332373674053001319821899523398709886257874928,
   35331629198463730494413901218401827639455361008, 25643740989331532156276580904913813662949347072, 98110158705255729871740513704954917583366782238, 7216268273986262723178022104901144440173503408,
   24646596332230319065199542974581873497084843904, 112494353924258541942162893981917222973285435584, 16676549033706909703254363226158815615460456416, 61951901117881259980067271304148445794717967808,
   29798635800250583746584982879433266448725517372, 8420998235622295745425071546917584374341729728, 3055379360170025263523126767061851532684723036, 42614315478881173641518997188051079608336846716,
   12134488403454967454950784317302373733562577088, 46849455249173143768739917599971110757723204608, 10666186837026500659910949761699354943128937464, 17665814599231865247206950609200913819727680504,
   3608134136993131361589011052450572220086751704, 22782317338813527374535777400967587723741529824, 30975950558940629990033635652074222897358983904, 28857390491288132916595542395964545913869417968,
   21307157739440586820759498594025539804168423358, 6067244201727483727475392158651186866781288544, 8832907299615932623603475304600456909863840252, 113468647797799294027218913176208587626096650108,
   14428695245644066458297771197982272956934708984, 108996136584570834871945921497564413457103148416, 56734323898899647013609456588104293813048325054, 7214347622822033229148885598991136478467354492,
   3607173811411016614574442799495568239233677246, 264099418814260408900319939328705173381982894058]

private def invMod243 (x : Nat) : Nat :=
  if x < 122 then
    if x < 61 then
      if x < 31 then
        if x < 16 then
          if x < 8 then
            if x < 4 then
              if x < 2 then
                if x < 1 then
                  0
                else
                  if x == 1 then 1 else 0
              else
                if x < 3 then
                  if x == 2 then 122 else 0
                else
                  0
            else
              if x < 6 then
                if x < 5 then
                  if x == 4 then 61 else 0
                else
                  if x == 5 then 146 else 0
              else
                if x < 7 then
                  0
                else
                  if x == 7 then 139 else 0
          else
            if x < 12 then
              if x < 10 then
                if x < 9 then
                  if x == 8 then 152 else 0
                else
                  0
              else
                if x < 11 then
                  if x == 10 then 73 else 0
                else
                  if x == 11 then 221 else 0
            else
              if x < 14 then
                if x < 13 then
                  0
                else
                  if x == 13 then 187 else 0
              else
                if x < 15 then
                  if x == 14 then 191 else 0
                else
                  0
        else
          if x < 24 then
            if x < 20 then
              if x < 18 then
                if x < 17 then
                  if x == 16 then 76 else 0
                else
                  if x == 17 then 143 else 0
              else
                if x < 19 then
                  0
                else
                  if x == 19 then 64 else 0
            else
              if x < 22 then
                if x < 21 then
                  if x == 20 then 158 else 0
                else
                  0
              else
                if x < 23 then
                  if x == 22 then 232 else 0
                else
                  if x == 23 then 74 else 0
          else
            if x < 28 then
              if x < 26 then
                if x < 25 then
                  0
                else
                  if x == 25 then 175 else 0
              else
                if x < 27 then
                  if x == 26 then 215 else 0
                else
                  0
            else
              if x < 30 then
                if x < 29 then
                  if x == 28 then 217 else 0
                else
                  if x == 29 then 176 else 0
              else
                0
      else
        if x < 46 then
          if x < 39 then
            if x < 35 then
              if x < 33 then
                if x < 32 then
                  if x == 31 then 196 else 0
                else
                  if x == 32 then 38 else 0
              else
                if x < 34 then
                  0
                else
                  if x == 34 then 193 else 0
            else
              if x < 37 then
                if x < 36 then
                  if x == 35 then 125 else 0
                else
                  0
              else
                if x < 38 then
                  if x == 37 then 46 else 0
                else
                  if x == 38 then 32 else 0
          else
            if x < 43 then
              if x < 41 then
                if x < 40 then
                  0
                else
                  if x == 40 then 79 else 0
              else
                if x < 42 then
                  if x == 41 then 83 else 0
                else
                  0
            else
              if x < 45 then
                if x < 44 then
                  if x == 43 then 130 else 0
                else
                  if x == 44 then 116 else 0
              else
                0
        else
          if x < 54 then
            if x < 50 then
              if x < 48 then
                if x < 47 then
                  if x == 46 then 37 else 0
                else
                  if x == 47 then 212 else 0
              else
                if x < 49 then
                  0
                else
                  if x == 49 then 124 else 0
            else
              if x < 52 then
                if x < 51 then
                  if x == 50 then 209 else 0
                else
                  0
              else
                if x < 53 then
                  if x == 52 then 229 else 0
                else
                  if x == 53 then 188 else 0
          else
            if x < 58 then
              if x < 56 then
                if x < 55 then
                  0
                else
                  if x == 55 then 190 else 0
              else
                if x < 57 then
                  if x == 56 then 230 else 0
                else
                  0
            else
              if x < 60 then
                if x < 59 then
                  if x == 58 then 88 else 0
                else
                  if x == 59 then 173 else 0
              else
                0
    else
      if x < 92 then
        if x < 77 then
          if x < 69 then
            if x < 65 then
              if x < 63 then
                if x < 62 then
                  if x == 61 then 4 else 0
                else
                  if x == 62 then 98 else 0
              else
                if x < 64 then
                  0
                else
                  if x == 64 then 19 else 0
            else
              if x < 67 then
                if x < 66 then
                  if x == 65 then 86 else 0
                else
                  0
              else
                if x < 68 then
                  if x == 67 then 214 else 0
                else
                  if x == 68 then 218 else 0
          else
            if x < 73 then
              if x < 71 then
                if x < 70 then
                  0
                else
                  if x == 70 then 184 else 0
              else
                if x < 72 then
                  if x == 71 then 89 else 0
                else
                  0
            else
              if x < 75 then
                if x < 74 then
                  if x == 73 then 10 else 0
                else
                  if x == 74 then 23 else 0
              else
                if x < 76 then
                  0
                else
                  if x == 76 then 16 else 0
        else
          if x < 85 then
            if x < 81 then
              if x < 79 then
                if x < 78 then
                  if x == 77 then 101 else 0
                else
                  0
              else
                if x < 80 then
                  if x == 79 then 40 else 0
                else
                  if x == 80 then 161 else 0
            else
              if x < 83 then
                if x < 82 then
                  0
                else
                  if x == 82 then 163 else 0
              else
                if x < 84 then
                  if x == 83 then 41 else 0
                else
                  0
          else
            if x < 89 then
              if x < 87 then
                if x < 86 then
                  if x == 85 then 223 else 0
                else
                  if x == 86 then 65 else 0
              else
                if x < 88 then
                  0
                else
                  if x == 88 then 58 else 0
            else
              if x < 91 then
                if x < 90 then
                  if x == 89 then 71 else 0
                else
                  0
              else
                if x == 91 then 235 else 0
      else
        if x < 107 then
          if x < 100 then
            if x < 96 then
              if x < 94 then
                if x < 93 then
                  if x == 92 then 140 else 0
                else
                  0
              else
                if x < 95 then
                  if x == 94 then 106 else 0
                else
                  if x == 95 then 110 else 0
            else
              if x < 98 then
                if x < 97 then
                  0
                else
                  if x == 97 then 238 else 0
              else
                if x < 99 then
                  if x == 98 then 62 else 0
                else
                  0
          else
            if x < 104 then
              if x < 102 then
                if x < 101 then
                  if x == 100 then 226 else 0
                else
                  if x == 101 then 77 else 0
              else
                if x < 103 then
                  0
                else
                  if x == 103 then 151 else 0
            else
              if x < 106 then
                if x < 105 then
                  if x == 104 then 236 else 0
                else
                  0
              else
                if x == 106 then 94 else 0
        else
          if x < 115 then
            if x < 111 then
              if x < 109 then
                if x < 108 then
                  if x == 107 then 134 else 0
                else
                  0
              else
                if x < 110 then
                  if x == 109 then 136 else 0
                else
                  if x == 110 then 95 else 0
            else
              if x < 113 then
                if x < 112 then
                  0
                else
                  if x == 112 then 115 else 0
              else
                if x < 114 then
                  if x == 113 then 200 else 0
                else
                  0
          else
            if x < 119 then
              if x < 117 then
                if x < 116 then
                  if x == 115 then 112 else 0
                else
                  if x == 116 then 44 else 0
              else
                if x < 118 then
                  0
                else
                  if x == 118 then 208 else 0
            else
              if x < 121 then
                if x < 120 then
                  if x == 119 then 194 else 0
                else
                  0
              else
                if x == 121 then 241 else 0
  else
    if x < 183 then
      if x < 153 then
        if x < 138 then
          if x < 130 then
            if x < 126 then
              if x < 124 then
                if x < 123 then
                  if x == 122 then 2 else 0
                else
                  0
              else
                if x < 125 then
                  if x == 124 then 49 else 0
                else
                  if x == 125 then 35 else 0
            else
              if x < 128 then
                if x < 127 then
                  0
                else
                  if x == 127 then 199 else 0
              else
                if x < 129 then
                  if x == 128 then 131 else 0
                else
                  0
          else
            if x < 134 then
              if x < 132 then
                if x < 131 then
                  if x == 130 then 43 else 0
                else
                  if x == 131 then 128 else 0
              else
                if x < 133 then
                  0
                else
                  if x == 133 then 148 else 0
            else
              if x < 136 then
                if x < 135 then
                  if x == 134 then 107 else 0
                else
                  0
              else
                if x < 137 then
                  if x == 136 then 109 else 0
                else
                  if x == 137 then 149 else 0
        else
          if x < 146 then
            if x < 142 then
              if x < 140 then
                if x < 139 then
                  0
                else
                  if x == 139 then 7 else 0
              else
                if x < 141 then
                  if x == 140 then 92 else 0
                else
                  0
            else
              if x < 144 then
                if x < 143 then
                  if x == 142 then 166 else 0
                else
                  if x == 143 then 17 else 0
              else
                if x < 145 then
                  0
                else
                  if x == 145 then 181 else 0
          else
            if x < 150 then
              if x < 148 then
                if x < 147 then
                  if x == 146 then 5 else 0
                else
                  0
              else
                if x < 149 then
                  if x == 148 then 133 else 0
                else
                  if x == 149 then 137 else 0
            else
              if x < 152 then
                if x < 151 then
                  0
                else
                  if x == 151 then 103 else 0
              else
                if x == 152 then 8 else 0
      else
        if x < 168 then
          if x < 161 then
            if x < 157 then
              if x < 155 then
                if x < 154 then
                  0
                else
                  if x == 154 then 172 else 0
              else
                if x < 156 then
                  if x == 155 then 185 else 0
                else
                  0
            else
              if x < 159 then
                if x < 158 then
                  if x == 157 then 178 else 0
                else
                  if x == 158 then 20 else 0
              else
                if x < 160 then
                  0
                else
                  if x == 160 then 202 else 0
          else
            if x < 165 then
              if x < 163 then
                if x < 162 then
                  if x == 161 then 80 else 0
                else
                  0
              else
                if x < 164 then
                  if x == 163 then 82 else 0
                else
                  if x == 164 then 203 else 0
            else
              if x < 167 then
                if x < 166 then
                  0
                else
                  if x == 166 then 142 else 0
              else
                if x == 167 then 227 else 0
        else
          if x < 176 then
            if x < 172 then
              if x < 170 then
                if x < 169 then
                  0
                else
                  if x == 169 then 220 else 0
              else
                if x < 171 then
                  if x == 170 then 233 else 0
                else
                  0
            else
              if x < 174 then
                if x < 173 then
                  if x == 172 then 154 else 0
                else
                  if x == 173 then 59 else 0
              else
                if x < 175 then
                  0
                else
                  if x == 175 then 25 else 0
          else
            if x < 180 then
              if x < 178 then
                if x < 177 then
                  if x == 176 then 29 else 0
                else
                  0
              else
                if x < 179 then
                  if x == 178 then 157 else 0
                else
                  if x == 179 then 224 else 0
            else
              if x < 182 then
                if x < 181 then
                  0
                else
                  if x == 181 then 145 else 0
              else
                if x == 182 then 239 else 0
    else
      if x < 213 then
        if x < 198 then
          if x < 191 then
            if x < 187 then
              if x < 185 then
                if x < 184 then
                  0
                else
                  if x == 184 then 70 else 0
              else
                if x < 186 then
                  if x == 185 then 155 else 0
                else
                  0
            else
              if x < 189 then
                if x < 188 then
                  if x == 187 then 13 else 0
                else
                  if x == 188 then 53 else 0
              else
                if x < 190 then
                  0
                else
                  if x == 190 then 55 else 0
          else
            if x < 195 then
              if x < 193 then
                if x < 192 then
                  if x == 191 then 14 else 0
                else
                  0
              else
                if x < 194 then
                  if x == 193 then 34 else 0
                else
                  if x == 194 then 119 else 0
            else
              if x < 197 then
                if x < 196 then
                  0
                else
                  if x == 196 then 31 else 0
              else
                if x == 197 then 206 else 0
        else
          if x < 206 then
            if x < 202 then
              if x < 200 then
                if x < 199 then
                  0
                else
                  if x == 199 then 127 else 0
              else
                if x < 201 then
                  if x == 200 then 113 else 0
                else
                  0
            else
              if x < 204 then
                if x < 203 then
                  if x == 202 then 160 else 0
                else
                  if x == 203 then 164 else 0
              else
                if x < 205 then
                  0
                else
                  if x == 205 then 211 else 0
          else
            if x < 210 then
              if x < 208 then
                if x < 207 then
                  if x == 206 then 197 else 0
                else
                  0
              else
                if x < 209 then
                  if x == 208 then 118 else 0
                else
                  if x == 209 then 50 else 0
            else
              if x < 212 then
                if x < 211 then
                  0
                else
                  if x == 211 then 205 else 0
              else
                if x == 212 then 47 else 0
      else
        if x < 228 then
          if x < 221 then
            if x < 217 then
              if x < 215 then
                if x < 214 then
                  0
                else
                  if x == 214 then 67 else 0
              else
                if x < 216 then
                  if x == 215 then 26 else 0
                else
                  0
            else
              if x < 219 then
                if x < 218 then
                  if x == 217 then 28 else 0
                else
                  if x == 218 then 68 else 0
              else
                if x < 220 then
                  0
                else
                  if x == 220 then 169 else 0
          else
            if x < 225 then
              if x < 223 then
                if x < 222 then
                  if x == 221 then 11 else 0
                else
                  0
              else
                if x < 224 then
                  if x == 223 then 85 else 0
                else
                  if x == 224 then 179 else 0
            else
              if x < 227 then
                if x < 226 then
                  0
                else
                  if x == 226 then 100 else 0
              else
                if x == 227 then 167 else 0
        else
          if x < 236 then
            if x < 232 then
              if x < 230 then
                if x < 229 then
                  0
                else
                  if x == 229 then 52 else 0
              else
                if x < 231 then
                  if x == 230 then 56 else 0
                else
                  0
            else
              if x < 234 then
                if x < 233 then
                  if x == 232 then 22 else 0
                else
                  if x == 233 then 170 else 0
              else
                if x < 235 then
                  0
                else
                  if x == 235 then 91 else 0
          else
            if x < 240 then
              if x < 238 then
                if x < 237 then
                  if x == 236 then 104 else 0
                else
                  0
              else
                if x < 239 then
                  if x == 238 then 97 else 0
                else
                  if x == 239 then 182 else 0
            else
              if x < 242 then
                if x < 241 then
                  0
                else
                  if x == 241 then 121 else 0
              else
                if x == 242 then 242 else 0

private def dlog2Mod243 (x : Nat) : Nat :=
  if x < 122 then
    if x < 61 then
      if x < 31 then
        if x < 16 then
          if x < 8 then
            if x < 4 then
              if x < 2 then
                if x < 1 then
                  0
                else
                  if x == 1 then 162 else 0
              else
                if x < 3 then
                  if x == 2 then 1 else 0
                else
                  0
            else
              if x < 6 then
                if x < 5 then
                  if x == 4 then 2 else 0
                else
                  if x == 5 then 23 else 0
              else
                if x < 7 then
                  0
                else
                  if x == 7 then 70 else 0
          else
            if x < 12 then
              if x < 10 then
                if x < 9 then
                  if x == 8 then 3 else 0
                else
                  0
              else
                if x < 11 then
                  if x == 10 then 24 else 0
                else
                  if x == 11 then 121 else 0
            else
              if x < 14 then
                if x < 13 then
                  0
                else
                  if x == 13 then 8 else 0
              else
                if x < 15 then
                  if x == 14 then 71 else 0
                else
                  0
        else
          if x < 24 then
            if x < 20 then
              if x < 18 then
                if x < 17 then
                  if x == 16 then 4 else 0
                else
                  if x == 17 then 33 else 0
              else
                if x < 19 then
                  0
                else
                  if x == 19 then 156 else 0
            else
              if x < 22 then
                if x < 21 then
                  if x == 20 then 25 else 0
                else
                  0
              else
                if x < 23 then
                  if x == 22 then 122 else 0
                else
                  if x == 23 then 65 else 0
          else
            if x < 28 then
              if x < 26 then
                if x < 25 then
                  0
                else
                  if x == 25 then 46 else 0
              else
                if x < 27 then
                  if x == 26 then 9 else 0
                else
                  0
            else
              if x < 30 then
                if x < 29 then
                  if x == 28 then 72 else 0
                else
                  if x == 29 then 37 else 0
              else
                0
      else
        if x < 46 then
          if x < 39 then
            if x < 35 then
              if x < 33 then
                if x < 32 then
                  if x == 31 then 20 else 0
                else
                  if x == 32 then 5 else 0
              else
                if x < 34 then
                  0
                else
                  if x == 34 then 34 else 0
            else
              if x < 37 then
                if x < 36 then
                  if x == 35 then 93 else 0
                else
                  0
              else
                if x < 38 then
                  if x == 37 then 96 else 0
                else
                  if x == 38 then 157 else 0
          else
            if x < 43 then
              if x < 41 then
                if x < 40 then
                  0
                else
                  if x == 40 then 26 else 0
              else
                if x < 42 then
                  if x == 41 then 53 else 0
                else
                  0
            else
              if x < 45 then
                if x < 44 then
                  if x == 43 then 130 else 0
                else
                  if x == 44 then 123 else 0
              else
                0
        else
          if x < 54 then
            if x < 50 then
              if x < 48 then
                if x < 47 then
                  if x == 46 then 66 else 0
                else
                  if x == 47 then 61 else 0
              else
                if x < 49 then
                  0
                else
                  if x == 49 then 140 else 0
            else
              if x < 52 then
                if x < 51 then
                  if x == 50 then 47 else 0
                else
                  0
              else
                if x < 53 then
                  if x == 52 then 10 else 0
                else
                  if x == 53 then 99 else 0
          else
            if x < 58 then
              if x < 56 then
                if x < 55 then
                  0
                else
                  if x == 55 then 144 else 0
              else
                if x < 57 then
                  if x == 56 then 73 else 0
                else
                  0
            else
              if x < 60 then
                if x < 59 then
                  if x == 58 then 38 else 0
                else
                  if x == 59 then 149 else 0
              else
                0
    else
      if x < 92 then
        if x < 77 then
          if x < 69 then
            if x < 65 then
              if x < 63 then
                if x < 62 then
                  if x == 61 then 160 else 0
                else
                  if x == 62 then 21 else 0
              else
                if x < 64 then
                  0
                else
                  if x == 64 then 6 else 0
            else
              if x < 67 then
                if x < 66 then
                  if x == 65 then 31 else 0
                else
                  0
              else
                if x < 68 then
                  if x == 67 then 44 else 0
                else
                  if x == 68 then 35 else 0
          else
            if x < 73 then
              if x < 71 then
                if x < 70 then
                  0
                else
                  if x == 70 then 94 else 0
              else
                if x < 72 then
                  if x == 71 then 51 else 0
                else
                  0
            else
              if x < 75 then
                if x < 74 then
                  if x == 73 then 138 else 0
                else
                  if x == 74 then 97 else 0
              else
                if x < 76 then
                  0
                else
                  if x == 76 then 158 else 0
        else
          if x < 85 then
            if x < 81 then
              if x < 79 then
                if x < 78 then
                  if x == 77 then 29 else 0
                else
                  0
              else
                if x < 80 then
                  if x == 79 then 136 else 0
                else
                  if x == 80 then 27 else 0
            else
              if x < 83 then
                if x < 82 then
                  0
                else
                  if x == 82 then 54 else 0
              else
                if x < 84 then
                  if x == 83 then 109 else 0
                else
                  0
          else
            if x < 89 then
              if x < 87 then
                if x < 86 then
                  if x == 85 then 56 else 0
                else
                  if x == 86 then 131 else 0
              else
                if x < 88 then
                  0
                else
                  if x == 88 then 124 else 0
            else
              if x < 91 then
                if x < 90 then
                  if x == 89 then 111 else 0
                else
                  0
              else
                if x == 91 then 78 else 0
      else
        if x < 107 then
          if x < 100 then
            if x < 96 then
              if x < 94 then
                if x < 93 then
                  if x == 92 then 67 else 0
                else
                  0
              else
                if x < 95 then
                  if x == 94 then 62 else 0
                else
                  if x == 95 then 17 else 0
            else
              if x < 98 then
                if x < 97 then
                  0
                else
                  if x == 97 then 58 else 0
              else
                if x < 99 then
                  if x == 98 then 141 else 0
                else
                  0
          else
            if x < 104 then
              if x < 102 then
                if x < 101 then
                  if x == 100 then 48 else 0
                else
                  if x == 101 then 133 else 0
              else
                if x < 103 then
                  0
                else
                  if x == 103 then 14 else 0
            else
              if x < 106 then
                if x < 105 then
                  if x == 104 then 11 else 0
                else
                  0
              else
                if x == 106 then 100 else 0
        else
          if x < 115 then
            if x < 111 then
              if x < 109 then
                if x < 108 then
                  if x == 107 then 117 else 0
                else
                  0
              else
                if x < 110 then
                  if x == 109 then 126 else 0
                else
                  if x == 110 then 145 else 0
            else
              if x < 113 then
                if x < 112 then
                  0
                else
                  if x == 112 then 74 else 0
              else
                if x < 114 then
                  if x == 113 then 113 else 0
                else
                  0
          else
            if x < 119 then
              if x < 117 then
                if x < 116 then
                  if x == 115 then 88 else 0
                else
                  if x == 116 then 39 else 0
              else
                if x < 118 then
                  0
                else
                  if x == 118 then 150 else 0
            else
              if x < 121 then
                if x < 120 then
                  if x == 119 then 103 else 0
                else
                  0
              else
                if x == 121 then 80 else 0
  else
    if x < 183 then
      if x < 153 then
        if x < 138 then
          if x < 130 then
            if x < 126 then
              if x < 124 then
                if x < 123 then
                  if x == 122 then 161 else 0
                else
                  0
              else
                if x < 125 then
                  if x == 124 then 22 else 0
                else
                  if x == 125 then 69 else 0
            else
              if x < 128 then
                if x < 127 then
                  0
                else
                  if x == 127 then 120 else 0
              else
                if x < 129 then
                  if x == 128 then 7 else 0
                else
                  0
          else
            if x < 134 then
              if x < 132 then
                if x < 131 then
                  if x == 130 then 32 else 0
                else
                  if x == 131 then 155 else 0
              else
                if x < 133 then
                  0
                else
                  if x == 133 then 64 else 0
            else
              if x < 136 then
                if x < 135 then
                  if x == 134 then 45 else 0
                else
                  0
              else
                if x < 137 then
                  if x == 136 then 36 else 0
                else
                  if x == 137 then 19 else 0
        else
          if x < 146 then
            if x < 142 then
              if x < 140 then
                if x < 139 then
                  0
                else
                  if x == 139 then 92 else 0
              else
                if x < 141 then
                  if x == 140 then 95 else 0
                else
                  0
            else
              if x < 144 then
                if x < 143 then
                  if x == 142 then 52 else 0
                else
                  if x == 143 then 129 else 0
              else
                if x < 145 then
                  0
                else
                  if x == 145 then 60 else 0
          else
            if x < 150 then
              if x < 148 then
                if x < 147 then
                  if x == 146 then 139 else 0
                else
                  0
              else
                if x < 149 then
                  if x == 148 then 98 else 0
                else
                  if x == 149 then 143 else 0
            else
              if x < 152 then
                if x < 151 then
                  0
                else
                  if x == 151 then 148 else 0
              else
                if x == 152 then 159 else 0
      else
        if x < 168 then
          if x < 161 then
            if x < 157 then
              if x < 155 then
                if x < 154 then
                  0
                else
                  if x == 154 then 30 else 0
              else
                if x < 156 then
                  if x == 155 then 43 else 0
                else
                  0
            else
              if x < 159 then
                if x < 158 then
                  if x == 157 then 50 else 0
                else
                  if x == 158 then 137 else 0
              else
                if x < 160 then
                  0
                else
                  if x == 160 then 28 else 0
          else
            if x < 165 then
              if x < 163 then
                if x < 162 then
                  if x == 161 then 135 else 0
                else
                  0
              else
                if x < 164 then
                  if x == 163 then 108 else 0
                else
                  if x == 164 then 55 else 0
            else
              if x < 167 then
                if x < 166 then
                  0
                else
                  if x == 166 then 110 else 0
              else
                if x == 167 then 77 else 0
        else
          if x < 176 then
            if x < 172 then
              if x < 170 then
                if x < 169 then
                  0
                else
                  if x == 169 then 16 else 0
              else
                if x < 171 then
                  if x == 170 then 57 else 0
                else
                  0
            else
              if x < 174 then
                if x < 173 then
                  if x == 172 then 132 else 0
                else
                  if x == 173 then 13 else 0
              else
                if x < 175 then
                  0
                else
                  if x == 175 then 116 else 0
          else
            if x < 180 then
              if x < 178 then
                if x < 177 then
                  if x == 176 then 125 else 0
                else
                  0
              else
                if x < 179 then
                  if x == 178 then 112 else 0
                else
                  if x == 179 then 87 else 0
            else
              if x < 182 then
                if x < 181 then
                  0
                else
                  if x == 181 then 102 else 0
              else
                if x == 182 then 79 else 0
    else
      if x < 213 then
        if x < 198 then
          if x < 191 then
            if x < 187 then
              if x < 185 then
                if x < 184 then
                  0
                else
                  if x == 184 then 68 else 0
              else
                if x < 186 then
                  if x == 185 then 119 else 0
                else
                  0
            else
              if x < 189 then
                if x < 188 then
                  if x == 187 then 154 else 0
                else
                  if x == 188 then 63 else 0
              else
                if x < 190 then
                  0
                else
                  if x == 190 then 18 else 0
          else
            if x < 195 then
              if x < 193 then
                if x < 192 then
                  if x == 191 then 91 else 0
                else
                  0
              else
                if x < 194 then
                  if x == 193 then 128 else 0
                else
                  if x == 194 then 59 else 0
            else
              if x < 197 then
                if x < 196 then
                  0
                else
                  if x == 196 then 142 else 0
              else
                if x == 197 then 147 else 0
        else
          if x < 206 then
            if x < 202 then
              if x < 200 then
                if x < 199 then
                  0
                else
                  if x == 199 then 42 else 0
              else
                if x < 201 then
                  if x == 200 then 49 else 0
                else
                  0
            else
              if x < 204 then
                if x < 203 then
                  if x == 202 then 134 else 0
                else
                  if x == 203 then 107 else 0
              else
                if x < 205 then
                  0
                else
                  if x == 205 then 76 else 0
          else
            if x < 210 then
              if x < 208 then
                if x < 207 then
                  if x == 206 then 15 else 0
                else
                  0
              else
                if x < 209 then
                  if x == 208 then 12 else 0
                else
                  if x == 209 then 115 else 0
            else
              if x < 212 then
                if x < 211 then
                  0
                else
                  if x == 211 then 86 else 0
              else
                if x == 212 then 101 else 0
      else
        if x < 228 then
          if x < 221 then
            if x < 217 then
              if x < 215 then
                if x < 214 then
                  0
                else
                  if x == 214 then 118 else 0
              else
                if x < 216 then
                  if x == 215 then 153 else 0
                else
                  0
            else
              if x < 219 then
                if x < 218 then
                  if x == 217 then 90 else 0
                else
                  if x == 218 then 127 else 0
              else
                if x < 220 then
                  0
                else
                  if x == 220 then 146 else 0
          else
            if x < 225 then
              if x < 223 then
                if x < 222 then
                  if x == 221 then 41 else 0
                else
                  0
              else
                if x < 224 then
                  if x == 223 then 106 else 0
                else
                  if x == 224 then 75 else 0
            else
              if x < 227 then
                if x < 226 then
                  0
                else
                  if x == 226 then 114 else 0
              else
                if x == 227 then 85 else 0
        else
          if x < 236 then
            if x < 232 then
              if x < 230 then
                if x < 229 then
                  0
                else
                  if x == 229 then 152 else 0
              else
                if x < 231 then
                  if x == 230 then 89 else 0
                else
                  0
            else
              if x < 234 then
                if x < 233 then
                  if x == 232 then 40 else 0
                else
                  if x == 233 then 105 else 0
              else
                if x < 235 then
                  0
                else
                  if x == 235 then 84 else 0
          else
            if x < 240 then
              if x < 238 then
                if x < 237 then
                  if x == 236 then 151 else 0
                else
                  0
              else
                if x < 239 then
                  if x == 238 then 104 else 0
                else
                  if x == 239 then 83 else 0
            else
              if x < 242 then
                if x < 241 then
                  0
                else
                  if x == 241 then 82 else 0
              else
                if x == 242 then 81 else 0

set_option maxRecDepth 40000

private def fastSyracForwardWeight243 (x y : Nat) : Nat :=
  2 ^ (162 - dlog2Mod243 (((3 * x + 1) % 243 * invMod243 y) % 243))

private def fastRowMod243 (x : Nat) : List Nat :=
  (unitsMod3Pow 5).map (fastSyracForwardWeight243 x)

private def rows54Mod243 : List (List Nat) :=
  (unitsMod3Pow 4).map fastRowMod243

private def fastSyracMatrix243 : List (List Nat) :=
  (unitsMod3Pow 5).map fastRowMod243

private theorem invMod243_check :
    (List.range 243).all (fun y => decide (y % 3 = 0) || decide ((y * invMod243 y) % 243 = 1)) = true := by
  decide

private theorem dlog2_pow2_243_check :
    (List.range 162).all (fun idx => decide (dlog2Mod243 ((2 ^ (idx + 1)) % 243) = idx + 1)) = true := by
  decide

private theorem dlog2Mod243_check :
    (List.range 243).all (fun z =>
      decide (z % 3 = 0) ||
      (decide (1 ≤ dlog2Mod243 z) && decide (dlog2Mod243 z ≤ 162) &&
       decide ((2 ^ dlog2Mod243 z) % 243 = z))) = true := by
  decide

private theorem invMod243_spec (y : Nat) (hy : y < 243) (hy3 : y % 3 ≠ 0) :
    (y * invMod243 y) % 243 = 1 := by
  have hmem : y ∈ List.range 243 := List.mem_range.mpr hy
  have h := (List.all_eq_true.mp invMod243_check) y hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h0 | h1
  · exact absurd h0 hy3
  · exact h1

private theorem dlog2_pow2_243_spec (idx : Nat) (hidx : idx < 162) :
    dlog2Mod243 ((2 ^ (idx + 1)) % 243) = idx + 1 := by
  have hmem : idx ∈ List.range 162 := List.mem_range.mpr hidx
  exact of_decide_eq_true ((List.all_eq_true.mp dlog2_pow2_243_check) idx hmem)

private theorem dlog2Mod243_spec (z : Nat) (hz : z < 243) (hz3 : z % 3 ≠ 0) :
    1 ≤ dlog2Mod243 z ∧ dlog2Mod243 z ≤ 162 ∧ (2 ^ dlog2Mod243 z) % 243 = z := by
  have hmem : z ∈ List.range 243 := List.mem_range.mpr hz
  have h := (List.all_eq_true.mp dlog2Mod243_check) z hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h0 | ⟨⟨h1, h2⟩, h3⟩
  · exact absurd h0 hz3
  · exact ⟨h1, h2, h3⟩

private def sumRange23c : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange23c n f + f n

private theorem foldl_range_add_23c (n : Nat) (f : Nat → Nat) (init : Nat) :
    (List.range n).foldl (fun acc i => acc + f i) init = init + sumRange23c n f := by
  induction n generalizing init with
  | zero => simp [sumRange23c]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, sumRange23c]
    omega

private theorem sumRange23c_unique (N target : Nat) (P : Nat → Bool) (f : Nat → Nat)
    (ht : target < N) (hP : ∀ i, i < N → P i = decide (i = target)) :
    sumRange23c N (fun i => if P i then f i else 0) = f target := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [sumRange23c]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | heq
    · have hne : N ≠ target := by omega
      have hPN : P N = false := by rw [hP N (by omega)]; exact decide_eq_false hne
      rw [hPN, ih hlt (fun i hi => hP i (by omega))]
      simp
    · subst heq
      have hPN : P target = true := by rw [hP target (by omega)]; exact decide_eq_true rfl
      have hzero : ∀ M, M ≤ target → sumRange23c M (fun i => if P i then f i else 0) = 0 := by
        intro M hM
        induction M with
        | zero => rfl
        | succ M ihM =>
          simp only [sumRange23c, ihM (by omega)]
          have hPM : P M = false := by rw [hP M (by omega)]; exact decide_eq_false (by omega)
          simp [hPM]
      rw [hPN, hzero target (Nat.le_refl target)]
      simp

private theorem syracForwardWeightMod3Pow_5_eq_fast (x y : Nat) (hy : y < 243) (hy3 : y % 3 ≠ 0) :
    syracForwardWeightMod3Pow 5 x y = fastSyracForwardWeight243 x y := by
  have hphi : 2 * 3 ^ (5 - 1) = 162 := rfl
  have hm : (3 : Nat) ^ 5 = 243 := rfl
  let u := (3 * x + 1) % 243
  have hu_lt : u < 243 := Nat.mod_lt _ (by decide)
  have hu3 : u % 3 ≠ 0 := by
    dsimp [u]
    have hmod : ((3 * x + 1) % 243) % 3 = (3 * x + 1) % 3 := Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 243)
    rw [hmod]
    omega
  let v := invMod243 y
  have hyv : (y * v) % 243 = 1 := invMod243_spec y hy hy3
  have hv3 : v % 3 ≠ 0 := by
    intro hv0
    have hmul : (y * v) % 3 = ((y % 3) * (v % 3)) % 3 := Nat.mul_mod y v 3
    have hd : ((y * v) % 243) % 3 = (y * v) % 3 := Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 243)
    rw [hyv] at hd
    rw [hv0, Nat.mul_zero] at hmul
    omega
  let z := (u * v) % 243
  have hz_lt : z < 243 := Nat.mod_lt _ (by decide)
  have hz3 : z % 3 ≠ 0 := by
    dsimp [z]
    have hd : ((u * v) % 243) % 3 = (u * v) % 3 := Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 243)
    have hm' : (u * v) % 3 = ((u % 3) * (v % 3)) % 3 := Nat.mul_mod u v 3
    rw [hd, hm']
    have hu_c : u % 3 = 1 ∨ u % 3 = 2 := by omega
    have hv_c : v % 3 = 1 ∨ v % 3 = 2 := by omega
    rcases hu_c with h1 | h1 <;> rcases hv_c with h2 | h2 <;> simp [h1, h2]
  obtain ⟨ha_ge, ha_le, ha_pow⟩ := dlog2Mod243_spec z hz_lt hz3
  let a0 := dlog2Mod243 z
  let idx0 := a0 - 1
  have hidx0_lt : idx0 < 162 := by dsimp [idx0, a0]; omega
  have ha0_eq : idx0 + 1 = a0 := by dsimp [idx0, a0]; omega
  have hmatch : ∀ idx, idx < 162 →
      (u == (y * 2 ^ (idx + 1)) % 243) = decide (idx = idx0) := by
    intro idx hidx
    by_cases h : idx = idx0
    · subst h
      rw [decide_eq_true rfl, beq_iff_eq]
      rw [ha0_eq]
      have hz_def : u * v % 243 = z := rfl
      calc
        u = u % 243 := (Nat.mod_eq_of_lt hu_lt).symm
        _ = (1 * u) % 243 := by rw [Nat.one_mul]
        _ = (((y * v) % 243) * (u % 243)) % 243 := by rw [hyv, Nat.mod_eq_of_lt hu_lt]
        _ = ((y * v) * u) % 243 := (Nat.mul_mod (y * v) u 243).symm
        _ = (y * (u * v)) % 243 := by rw [Nat.mul_assoc, Nat.mul_comm v u]
        _ = ((y % 243) * ((u * v) % 243)) % 243 := Nat.mul_mod y (u * v) 243
        _ = ((y % 243) * ((2 ^ a0) % 243)) % 243 := by rw [hz_def, ← ha_pow]
        _ = (y * 2 ^ a0) % 243 := (Nat.mul_mod y (2 ^ a0) 243).symm
    · rw [decide_eq_false h, beq_eq_false_iff_ne, ne_eq]
      intro hbad
      have hz_eq : z = (2 ^ (idx + 1)) % 243 := by
        calc
          z = (u * v) % 243 := rfl
          _ = (((u % 243) * (v % 243)) % 243) := by rw [Nat.mul_mod]
          _ = ((((y * 2 ^ (idx + 1)) % 243) * (v % 243)) % 243) := by rw [Nat.mod_eq_of_lt hu_lt, hbad]
          _ = ((y * 2 ^ (idx + 1)) * v) % 243 := (Nat.mul_mod _ v 243).symm
          _ = ((y * v) * 2 ^ (idx + 1)) % 243 := by rw [Nat.mul_right_comm]
          _ = (((y * v) % 243) * (2 ^ (idx + 1) % 243)) % 243 := Nat.mul_mod _ _ 243
          _ = (1 * (2 ^ (idx + 1) % 243)) % 243 := by rw [hyv]
          _ = (2 ^ (idx + 1)) % 243 := by rw [Nat.one_mul, Nat.mod_mod]
      have hpow_eq : (2 ^ (idx + 1)) % 243 = (2 ^ (idx0 + 1)) % 243 := by
        rw [← hz_eq, ha0_eq, ha_pow]
      have hdlog_eq := congrArg dlog2Mod243 hpow_eq
      rw [dlog2_pow2_243_spec idx hidx, dlog2_pow2_243_spec idx0 hidx0_lt] at hdlog_eq
      omega
  unfold syracForwardWeightMod3Pow
  rw [hphi, hm, foldl_range_add_23c, Nat.zero_add]
  have hu_def : (3 * x + 1) % 243 = u := rfl
  rw [hu_def, sumRange23c_unique 162 idx0 _ _ hidx0_lt hmatch, ha0_eq]
  rfl

private theorem syracMatrixMod3Pow_5_eq_fast :
    syracMatrixMod3Pow 5 = fastSyracMatrix243 := by
  unfold syracMatrixMod3Pow fastSyracMatrix243
  apply List.map_congr_left
  intro x _
  unfold rowMod3Pow fastRowMod243
  apply List.map_congr_left
  intro y hy
  unfold unitsMod3Pow at hy
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hy
  exact syracForwardWeightMod3Pow_5_eq_fast x y hy.1 hy.2

private theorem units5_split_23c :
    unitsMod3Pow 5 = unitsMod3Pow 4 ++ (unitsMod3Pow 4).map (· + 81) ++ (unitsMod3Pow 4).map (· + 162) := by
  decide

private theorem fastRowMod243_add81 (r : Nat) :
    fastRowMod243 (r + 81) = fastRowMod243 r := by
  unfold fastRowMod243 fastSyracForwardWeight243
  apply List.map_congr_left
  intro y _
  have hm : (3 * (r + 81) + 1) % 243 = (3 * r + 1) % 243 := by omega
  rw [hm]

private theorem fastRowMod243_add162 (r : Nat) :
    fastRowMod243 (r + 162) = fastRowMod243 r := by
  unfold fastRowMod243 fastSyracForwardWeight243
  apply List.map_congr_left
  intro y _
  have hm : (3 * (r + 162) + 1) % 243 = (3 * r + 1) % 243 := by omega
  rw [hm]

private theorem fastSyracMatrix243_split :
    fastSyracMatrix243 = rows54Mod243 ++ rows54Mod243 ++ rows54Mod243 := by
  unfold fastSyracMatrix243 rows54Mod243
  rw [units5_split_23c, List.map_append, List.map_append, List.map_map, List.map_map]
  have h81 : (unitsMod3Pow 4).map (fastRowMod243 ∘ (· + 81)) = (unitsMod3Pow 4).map fastRowMod243 :=
    List.map_congr_left (fun r _ => fastRowMod243_add81 r)
  have h162 : (unitsMod3Pow 4).map (fastRowMod243 ∘ (· + 162)) = (unitsMod3Pow 4).map fastRowMod243 :=
    List.map_congr_left (fun r _ => fastRowMod243_add162 r)
  rw [h81, h162]

private theorem addVecInt_zero_right_23c (xs : List Int) (m : Nat) (h : xs.length = m) :
    addVecInt xs (List.replicate m 0) = xs := by
  induction xs generalizing m with
  | nil => simp at h; subst h; rfl
  | cons x xs ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      simp only [List.length_cons] at h
      simp only [List.replicate_succ, addVecInt, Int.add_zero, ih m (by omega)]

private theorem addVecInt_assoc_23c (a b c : List Int)
    (hab : a.length = b.length) (hbc : b.length = c.length) :
    addVecInt (addVecInt a b) c = addVecInt a (addVecInt b c) := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => cases c with | nil => rfl | cons _ _ => simp at hbc
    | cons _ _ => simp at hab
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      cases c with
      | nil => simp at hbc
      | cons z zs =>
        simp only [List.length_cons] at hab hbc
        simp only [addVecInt, List.cons.injEq]
        exact ⟨by omega, ih ys zs (by omega) (by omega)⟩

private theorem addVecInt_length_23c (a b : List Int) (h : a.length = b.length) :
    (addVecInt a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at h
  | cons _ _ ih =>
    cases b with
    | nil => simp at h
    | cons _ _ =>
      simp only [addVecInt, List.length_cons] at h ⊢
      exact congrArg (· + 1) (ih _ (by omega))

private theorem scaleRowInt_length_23c (k : Int) (r : List Nat) :
    (scaleRowInt k r).length = r.length := by
  induction r with
  | nil => rfl
  | cons _ _ ih => simp [scaleRowInt, ih]

private theorem matVecMul_len_23c (m : Nat) (W : List (List Nat)) (d : List Int)
    (hW : ∀ r ∈ W, r.length = m) : (matVecMul m W d).length = m := by
  induction W generalizing d with
  | nil => simp [matVecMul]
  | cons r rs ih =>
    cases d with
    | nil => simp [matVecMul]
    | cons c cs =>
      simp only [matVecMul]
      have hr : r.length = m := hW r (by simp)
      have hrs : ∀ r0 ∈ rs, r0.length = m := fun r0 h0 => hW r0 (by simp [h0])
      have hsc : (scaleRowInt c r).length = m := by rw [scaleRowInt_length_23c, hr]
      rw [addVecInt_length_23c _ _ (by rw [hsc, ih cs hrs]), hsc]

private theorem matVecMul_append_23c (m : Nat) (W1 W2 : List (List Nat)) (v1 v2 : List Int)
    (h1 : W1.length = v1.length)
    (hW1 : ∀ r ∈ W1, r.length = m) (hW2 : ∀ r ∈ W2, r.length = m) :
    matVecMul m (W1 ++ W2) (v1 ++ v2) = addVecInt (matVecMul m W1 v1) (matVecMul m W2 v2) := by
  induction W1 generalizing v1 with
  | nil =>
    cases v1 with
    | nil =>
      simp only [List.nil_append, matVecMul]
      have h0 : ∀ a : List Int, a.length = m → addVecInt (List.replicate m 0) a = a := by
        clear h1 hW1 hW2 W2
        intro a ha
        induction a generalizing m with
        | nil => simp at ha; subst ha; rfl
        | cons x xs iha =>
          cases m with
          | zero => simp at ha
          | succ m =>
            simp only [List.length_cons] at ha
            simp only [List.replicate_succ, addVecInt, Int.zero_add, List.cons.injEq, true_and]
            exact iha m (Nat.succ.inj ha)
      exact (h0 _ (matVecMul_len_23c m W2 v2 hW2)).symm
    | cons _ _ => simp at h1
  | cons r rs ih =>
    cases v1 with
    | nil => simp at h1
    | cons c cs =>
      simp only [List.length_cons] at h1
      have hr : r.length = m := hW1 r (by simp)
      have hrs : ∀ r0 ∈ rs, r0.length = m := fun r0 h0 => hW1 r0 (by simp [h0])
      simp only [List.cons_append, matVecMul]
      rw [ih cs (by omega) hrs]
      have hsc_len : (scaleRowInt c r).length = m := by rw [scaleRowInt_length_23c, hr]
      exact (addVecInt_assoc_23c _ _ _ (by rw [hsc_len, matVecMul_len_23c m rs cs hrs])
        (by rw [matVecMul_len_23c m rs cs hrs, matVecMul_len_23c m W2 v2 hW2])).symm

private theorem matVecMul_addVecInt_23c (m : Nat) (W : List (List Nat)) :
    ∀ u v : List Int, u.length = v.length → (∀ r ∈ W, r.length = m) →
      matVecMul m W (addVecInt u v) = addVecInt (matVecMul m W u) (matVecMul m W v) := by
  induction W with
  | nil =>
    intro u v _ _
    simp only [matVecMul]
    exact (addVecInt_zero_right_23c (List.replicate m 0) m (List.length_replicate)).symm
  | cons r rs ih =>
    intro u v huv hW
    cases u with
    | nil => cases v with | nil => simp [addVecInt, matVecMul, addVecInt_zero_right_23c _ m List.length_replicate] | cons _ _ => simp at huv
    | cons x xs =>
      cases v with
      | nil => simp at huv
      | cons y ys =>
        simp only [List.length_cons] at huv
        have hr : r.length = m := hW r (by simp)
        have hrs : ∀ r0 ∈ rs, r0.length = m := fun r0 h0 => hW r0 (by simp [h0])
        simp only [addVecInt, matVecMul]
        rw [ih xs ys (by omega) hrs]
        have hsc_add : scaleRowInt (x + y) r = addVecInt (scaleRowInt x r) (scaleRowInt y r) := by
          clear ih huv hrs hW hr
          induction r with
          | nil => rfl
          | cons w ws ihw => simp only [scaleRowInt, addVecInt, List.cons.injEq, ihw, and_true]; rw [Int.add_mul]
        rw [hsc_add]
        have hpair : ∀ a b c0 d0 : List Int, a.length = b.length → c0.length = d0.length → a.length = c0.length →
            addVecInt (addVecInt a b) (addVecInt c0 d0) = addVecInt (addVecInt a c0) (addVecInt b d0) := by
          intro a
          induction a with
          | nil => intro b c0 d0 h1 h2 h3; cases b <;> cases c0 <;> cases d0 <;> first | rfl | simp at h1 h2 h3
          | cons a1 as iha =>
            intro b c0 d0 h1 h2 h3
            cases b with | nil => simp at h1 | cons b1 bs =>
            cases c0 with | nil => simp at h3 | cons c1 cs =>
            cases d0 with | nil => simp at h2 | cons d1 ds =>
            simp only [List.length_cons] at h1 h2 h3
            simp only [addVecInt, List.cons.injEq]
            exact ⟨by omega, iha bs cs ds (by omega) (by omega) (by omega)⟩
        exact hpair _ _ _ _ (by rw [scaleRowInt_length_23c, scaleRowInt_length_23c])
          (by rw [matVecMul_len_23c m rs xs hrs, matVecMul_len_23c m rs ys hrs])
          (by rw [scaleRowInt_length_23c, hr, matVecMul_len_23c m rs xs hrs])

private theorem rows54Mod243_row_len : ∀ r ∈ rows54Mod243, r.length = 162 := by
  intro r hr
  unfold rows54Mod243 at hr
  rw [List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  unfold fastRowMod243
  rw [List.length_map]
  decide

private theorem rows54Mod243_len : rows54Mod243.length = 54 := by
  unfold rows54Mod243
  rw [List.length_map]
  decide

private def fold3Blocks243 (v : List Int) : List Int :=
  addVecInt (v.take 54) (addVecInt ((v.drop 54).take 54) (v.drop 108))

private theorem stat243_blocks_eq :
    stationaryMod243 = stationaryMod243.take 54 ++ (stationaryMod243.drop 54).take 54 ++ stationaryMod243.drop 108 := by
  decide

private theorem stat243_fold3_eq :
    fold3Blocks243 stationaryMod243 =
      scaleVecNat 324518553658426744797554530058241 stationaryMod81 := by
  decide

private theorem stat243_scale_prod :
    324518553658426744797554530058241 * 18014398509481983 =
      5846006549323611672814739330865132078623730171903 := by
  decide

private theorem stat243_reduced_eigen_check :
    matVecMul 162 rows54Mod243 stationaryMod81 =
      scaleVecNat 18014398509481983 stationaryMod243 := by
  decide

/-- Non-uniformity of Syracuse stationary measure modulo 243:
    uniform mass [1, ..., 1] fails stationarity on (ℤ/243ℤ)ˣ. -/
theorem uniform_not_stationary_mod_243 :
    matVecMul 162 (syracMatrixMod3Pow 5) (List.replicate 162 1) ≠
      scaleVecNat 5846006549323611672814739330865132078623730171903 (List.replicate 162 1) := by
  intro h
  have hproj := stationary_eigenvector_projects_down_steps 3 2 (by decide)
    (List.replicate 162 1) (by decide) h
  have hbad :
      matVecMul 6 (syracMatrixMod3Pow 2) (projectTowerMod3Pow 3 2 (List.replicate 162 1)) ≠
        scaleVecNat (2 ^ (2 * 3 ^ (2 - 1)) - 1) (projectTowerMod3Pow 3 2 (List.replicate 162 1)) := by
    decide
  exact hbad hproj

private theorem stat243_sum_check :
    sumInt stationaryMod243 = 5846006549323611672814739330865132078623730171903 := by
  decide

private theorem scaleVecNat_mul_23c (a b : Nat) (xs : List Int) :
    scaleVecNat a (scaleVecNat b xs) = scaleVecNat (a * b) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [scaleVecNat, ih, Int.natCast_mul, Int.mul_assoc]

private theorem matVecMul_scaleVecNat_23c (m s : Nat) (W : List (List Nat)) (d : List Int) :
    matVecMul m W (scaleVecNat s d) = scaleVecNat s (matVecMul m W d) := by
  induction W generalizing d with
  | nil =>
    simp only [matVecMul]
    have aux : ∀ k, List.replicate k (0 : Int) = scaleVecNat s (List.replicate k 0) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk => rw [List.replicate_succ, scaleVecNat, Int.mul_zero, ← ihk]
    exact aux m
  | cons r rs ih =>
    cases d with
    | nil =>
      simp only [scaleVecNat, matVecMul]
      have aux : ∀ k, List.replicate k (0 : Int) = scaleVecNat s (List.replicate k 0) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => rw [List.replicate_succ, scaleVecNat, Int.mul_zero, ← ihk]
      exact aux m
    | cons c cs =>
      have hsc_add : ∀ xs ys : List Int,
          addVecInt (scaleVecNat s xs) (scaleVecNat s ys) = scaleVecNat s (addVecInt xs ys) := by
        intro xs ys
        induction xs generalizing ys with
        | nil => cases ys <;> simp [addVecInt, scaleVecNat]
        | cons x xs iha =>
          cases ys with
          | nil => simp [addVecInt, scaleVecNat]
          | cons y ys => simp only [addVecInt, scaleVecNat, List.cons.injEq, iha ys, and_true]; rw [Int.mul_add]
      have hsc_row : ∀ c0 r0, scaleRowInt ((s : Int) * c0) r0 = scaleVecNat s (scaleRowInt c0 r0) := by
        intro c0 r0
        induction r0 with
        | nil => rfl
        | cons w ws ihw => simp only [scaleRowInt, scaleVecNat, List.cons.injEq, ihw, and_true]; rw [Int.mul_assoc]
      simp only [scaleVecNat, matVecMul, hsc_row, ih cs, hsc_add]

private theorem stat243_eigen_check :
    matVecMul 162 (syracMatrixMod3Pow 5) stationaryMod243 =
      scaleVecNat 5846006549323611672814739330865132078623730171903 stationaryMod243 := by
  let v0 := stationaryMod243.take 54
  let v1 := (stationaryMod243.drop 54).take 54
  let v2 := stationaryMod243.drop 108
  have hv0 : v0.length = 54 := rfl
  have hv1 : v1.length = 54 := rfl
  have hv2 : v2.length = 54 := rfl
  have hW_len : rows54Mod243.length = 54 := rows54Mod243_len
  have hW2_len : (rows54Mod243 ++ rows54Mod243).length = 108 := by
    rw [List.length_append, hW_len]
  have hv01_len : (v0 ++ v1).length = 108 := by rw [List.length_append, hv0, hv1]
  have hW2_rows : ∀ r ∈ rows54Mod243 ++ rows54Mod243, r.length = 162 := by
    intro r hr
    rw [List.mem_append] at hr
    rcases hr with h | h <;> exact rows54Mod243_row_len r h
  rw [syracMatrixMod3Pow_5_eq_fast, fastSyracMatrix243_split]
  have hblocks : stationaryMod243 = (v0 ++ v1) ++ v2 := stat243_blocks_eq
  rw [hblocks]
  rw [matVecMul_append_23c 162 (rows54Mod243 ++ rows54Mod243) rows54Mod243 (v0 ++ v1) v2
        (by rw [hW2_len, hv01_len]) hW2_rows rows54Mod243_row_len]
  rw [matVecMul_append_23c 162 rows54Mod243 rows54Mod243 v0 v1
        (by rw [hW_len, hv0]) rows54Mod243_row_len rows54Mod243_row_len]
  rw [addVecInt_assoc_23c _ _ _
        (by rw [matVecMul_len_23c 162 rows54Mod243 v0 rows54Mod243_row_len,
                matVecMul_len_23c 162 rows54Mod243 v1 rows54Mod243_row_len])
        (by rw [matVecMul_len_23c 162 rows54Mod243 v1 rows54Mod243_row_len,
                matVecMul_len_23c 162 rows54Mod243 v2 rows54Mod243_row_len])]
  rw [← matVecMul_addVecInt_23c 162 rows54Mod243 v1 v2 (by omega) rows54Mod243_row_len]
  rw [← matVecMul_addVecInt_23c 162 rows54Mod243 v0 (addVecInt v1 v2)
        (by rw [addVecInt_length_23c v1 v2 (by omega), hv0, hv1]) rows54Mod243_row_len]
  have hfold : addVecInt v0 (addVecInt v1 v2) = fold3Blocks243 stationaryMod243 := rfl
  rw [hfold, stat243_fold3_eq, matVecMul_scaleVecNat_23c, stat243_reduced_eigen_check,
      scaleVecNat_mul_23c, stat243_scale_prod, ← hblocks]

/-- Exact Stationary Eigenvector on (ℤ/243ℤ)ˣ:
    sumInt stationaryMod243 = 2^162 - 1 and
    π_243 * W_243 = (2^162 - 1) * π_243. -/
theorem stationary_eigenvector_mod_243 :
    sumInt stationaryMod243 = 5846006549323611672814739330865132078623730171903 ∧
    matVecMul 162 (syracMatrixMod3Pow 5) stationaryMod243 =
      scaleVecNat 5846006549323611672814739330865132078623730171903 stationaryMod243 :=
  ⟨stat243_sum_check, stat243_eigen_check⟩

private theorem projectMod3Pow_scaleVecNat_23c (k s : Nat) (v : List Int) :
    projectMod3Pow k (scaleVecNat s v) = scaleVecNat s (projectMod3Pow k v) := by
  have hgetD : ∀ i (xs : List Int), (scaleVecNat s xs).getD i 0 = (s : Int) * xs.getD i 0 := by
    intro i xs
    induction xs generalizing i with
    | nil => simp [scaleVecNat, List.getD]
    | cons x xs ih =>
      cases i with
      | zero => simp [scaleVecNat, List.getD]
      | succ i =>
        change (scaleVecNat s xs).getD i 0 = (s : Int) * xs.getD i 0
        exact ih i
  have hfold : ∀ r (idxs : List Nat) (init : Int),
      idxs.foldl (fun acc i =>
        if (unitsMod3Pow (k + 1)).getD i 0 % 3 ^ k == r then acc + (scaleVecNat s v).getD i 0 else acc)
        ((s : Int) * init) =
      (s : Int) * idxs.foldl (fun acc i =>
        if (unitsMod3Pow (k + 1)).getD i 0 % 3 ^ k == r then acc + v.getD i 0 else acc) init := by
    intro r idxs
    induction idxs with
    | nil => intro init; rfl
    | cons idx idxs ih =>
      intro init
      simp only [List.foldl_cons]
      by_cases hc : ((unitsMod3Pow (k + 1)).getD idx 0 % 3 ^ k == r) = true
      · simp only [hc, ↓reduceIte]
        have hstep : (s : Int) * init + (scaleVecNat s v).getD idx 0 = (s : Int) * (init + v.getD idx 0) := by
          rw [hgetD, Int.mul_add]
        rw [hstep, ih]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ih init
  unfold projectMod3Pow
  have aux : ∀ rs : List Nat,
      rs.map (fun r => (List.range (unitsMod3Pow (k + 1)).length).foldl
        (fun acc i => if (unitsMod3Pow (k + 1)).getD i 0 % 3 ^ k == r then acc + (scaleVecNat s v).getD i 0 else acc) 0) =
      scaleVecNat s (rs.map (fun r => (List.range (unitsMod3Pow (k + 1)).length).foldl
        (fun acc i => if (unitsMod3Pow (k + 1)).getD i 0 % 3 ^ k == r then acc + v.getD i 0 else acc) 0)) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, scaleVecNat, List.cons.injEq]
      refine ⟨?_, ih⟩
      change List.foldl _ ((s : Int) * 0) _ = _
      exact hfold r (List.range (unitsMod3Pow (k + 1)).length) 0
  exact aux (unitsMod3Pow k)

private theorem stat81_proj27_check :
    projectMod3Pow 3 stationaryMod81 = scaleVecNat 68719738881 stationaryMod27 := by
  decide

private theorem stat27_proj9_check :
    projectMod3Pow 2 stationaryMod27 = scaleVecNat 4161 stationaryMod9 := by
  decide

/-- Projective Coherence ((ℤ/243ℤ)ˣ ↠ (ℤ/81ℤ)ˣ):
    summing stationaryMod243 along mod-81 fibers equals (2^162 - 1) / (2^54 - 1) * π_81. -/
theorem stationary_projective_compat_243_to_81 :
    projectMod3Pow 4 stationaryMod243 =
      scaleVecNat 324518553658426744797554530058241 stationaryMod81 := by
  decide

/-- Projective Coherence ((ℤ/243ℤ)ˣ ↠ (ℤ/27ℤ)ˣ):
    summing stationaryMod243 via projectTowerMod3Pow 2 3 recovers (2^162 - 1)/(2^18 - 1) * π_27. -/
theorem stationary_projective_compat_243_to_27 :
    projectTowerMod3Pow 2 3 stationaryMod243 =
      scaleVecNat 22300830269446873167754772512960987242168321 stationaryMod27 := by
  change projectMod3Pow 3 (projectMod3Pow 4 stationaryMod243) = _
  rw [stationary_projective_compat_243_to_81, projectMod3Pow_scaleVecNat_23c, stat81_proj27_check,
      scaleVecNat_mul_23c]

/-- Projective Coherence ((ℤ/243ℤ)ˣ ↠ (ℤ/9ℤ)ˣ):
    summing stationaryMod243 via projectTowerMod3Pow 3 2 recovers (2^162 - 1)/(2^6 - 1) * π_9. -/
theorem stationary_projective_compat_243_to_9 :
    projectTowerMod3Pow 3 2 stationaryMod243 =
      scaleVecNat 92793754751168439251027608426430667914662383681 stationaryMod9 := by
  change projectMod3Pow 2 (projectTowerMod3Pow 2 3 stationaryMod243) = _
  rw [stationary_projective_compat_243_to_27, projectMod3Pow_scaleVecNat_23c, stat27_proj9_check,
      scaleVecNat_mul_23c]

private theorem subVecInt_len_23c (xs ys : List Int) (h : xs.length = ys.length) :
    (subVecInt xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons _ xs ih =>
    cases ys with
    | nil => simp at h
    | cons _ ys =>
      simp only [subVecInt, List.length_cons] at h ⊢
      rw [ih ys (by omega)]

private theorem sumInt_subVecInt_23c (xs ys : List Int) (h : xs.length = ys.length) :
    sumInt (subVecInt xs ys) = sumInt xs - sumInt ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [subVecInt, sumInt, List.length_cons] at h ⊢
      rw [ih ys (by omega)]
      omega

private theorem iterMatVecMul_stat243 :
    ∀ t : Nat,
      iterMatVecMul 162 t (syracMatrixMod3Pow 5) stationaryMod243 =
        scaleVecNat (5846006549323611672814739330865132078623730171903 ^ t) stationaryMod243 := by
  intro t
  induction t with
  | zero =>
    simp only [iterMatVecMul, Nat.pow_zero]
    have h1 : ∀ l : List Int, scaleVecNat 1 l = l := by
      intro l
      induction l with
      | nil => rfl
      | cons _ _ ih => simp [scaleVecNat, ih]
    exact (h1 _).symm
  | succ t ih =>
    have hstep : ∀ k d, iterMatVecMul 162 (k + 1) (syracMatrixMod3Pow 5) d =
        matVecMul 162 (syracMatrixMod3Pow 5) (iterMatVecMul 162 k (syracMatrixMod3Pow 5) d) := by
      intro k
      induction k with
      | zero => intro d; rfl
      | succ k ihk => intro d; simp only [iterMatVecMul]; exact ihk (matVecMul 162 (syracMatrixMod3Pow 5) d)
    rw [hstep t stationaryMod243, ih, matVecMul_scaleVecNat_23c, stat243_eigen_check,
        scaleVecNat_mul_23c, Nat.pow_succ, Nat.mul_comm _ 5846006549323611672814739330865132078623730171903]

private theorem subVecInt_addVec_linearity_23c (m : Nat) :
    ∀ (t : Nat) (W : List (List Nat)) (u v : List Int),
      u.length = m → v.length = m → (∀ r ∈ W, r.length = m) →
      iterMatVecMul m t W (subVecInt u v) = subVecInt (iterMatVecMul m t W u) (iterMatVecMul m t W v) := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _ _; rfl
  | succ t ih =>
    intro W u v hu hv hW
    have hmat : ∀ xs ys, xs.length = ys.length →
        matVecMul m W (subVecInt xs ys) = subVecInt (matVecMul m W xs) (matVecMul m W ys) := by
      clear ih u v hu hv t
      induction W with
      | nil =>
        intro xs ys _
        simp only [matVecMul]
        have aux : ∀ k, subVecInt (List.replicate k (0 : Int)) (List.replicate k 0) = List.replicate k 0 := by
          intro k; induction k with | zero => rfl | succ k ihk => rw [List.replicate_succ, subVecInt, ihk]; rfl
        exact (aux m).symm
      | cons r rs ihr =>
        intro xs ys hxy
        cases xs with
        | nil =>
          cases ys with
          | nil =>
            simp only [subVecInt, matVecMul]
            have aux : ∀ k, subVecInt (List.replicate k (0 : Int)) (List.replicate k 0) = List.replicate k 0 := by
              intro k; induction k with | zero => rfl | succ k ihk => rw [List.replicate_succ, subVecInt, ihk]; rfl
            exact (aux m).symm
          | cons _ _ => simp at hxy
        | cons x xs =>
          cases ys with
          | nil => simp at hxy
          | cons y ys =>
            simp only [subVecInt, matVecMul]
            have hr : r.length = m := hW r (by simp)
            have hrs : ∀ r0 ∈ rs, r0.length = m := fun r0 h0 => hW r0 (by simp [h0])
            have hadd_sub : ∀ a b c d : List Int, a.length = b.length → c.length = d.length → a.length = c.length →
                addVecInt (subVecInt a b) (subVecInt c d) = subVecInt (addVecInt a c) (addVecInt b d) := by
              intro a
              induction a with
              | nil => intro b c d hab hcd hac; cases b <;> cases c <;> cases d <;> first | rfl | simp at hab hcd hac
              | cons a1 as iha =>
                intro b c d hab hcd hac
                cases b with | nil => simp at hab | cons b1 bs =>
                cases c with | nil => simp at hac | cons c1 cs =>
                cases d with | nil => simp at hcd | cons d1 ds =>
                simp only [subVecInt, addVecInt, List.cons.injEq, List.length_cons] at hab hcd hac ⊢
                refine ⟨by omega, iha bs cs ds (by omega) (by omega) (by omega)⟩
            have hsc_sub : scaleRowInt (x - y) r = subVecInt (scaleRowInt x r) (scaleRowInt y r) := by
              clear ihr hxy hr hadd_sub hrs hW
              induction r with
              | nil => rfl
              | cons w ws ihw => simp only [scaleRowInt, subVecInt, List.cons.injEq, ihw, and_true]; rw [Int.sub_mul]
            rw [ihr hrs xs ys (by simp at hxy; omega), hsc_sub]
            exact hadd_sub _ _ _ _ (by rw [scaleRowInt_length_23c, scaleRowInt_length_23c])
              (by rw [matVecMul_len_23c m rs xs hrs, matVecMul_len_23c m rs ys hrs])
              (by rw [scaleRowInt_length_23c, hr, matVecMul_len_23c m rs xs hrs])
    simp only [iterMatVecMul]
    rw [hmat u v (by omega), ih W _ _ (matVecMul_len_23c m W u hW) (matVecMul_len_23c m W v hW) hW]

/-- Geometric ℓ¹ Contraction to stationaryMod243 on (ℤ/243ℤ)ˣ:
    every equal-mass distribution p on (ℤ/243ℤ)ˣ converges exponentially to stationaryMod243
    under syracMatrixMod3Pow 5 iterations via universal_mod3pow_exponential_tv_decay. -/
theorem mod243_converges_to_stationary (t : Nat) (p : List Int)
    (hp_len : p.length = 162)
    (hp_sum : sumInt p = 5846006549323611672814739330865132078623730171903) :
    let R := 5846006549323611672814739330865132078623730171903
    let C := 2 * R - 324
    C < 2 * R ∧
    2 ^ t * l1NormInt (subVecInt (iterMatVecMul 162 t (syracMatrixMod3Pow 5) p)
        (scaleVecNat (R ^ t) stationaryMod243)) ≤
      C ^ t * l1NormInt (subVecInt p stationaryMod243) := by
  let R := 5846006549323611672814739330865132078623730171903
  let C := 2 * R - 324
  have hpi_len : stationaryMod243.length = 162 := rfl
  let d := subVecInt p stationaryMod243
  have hd_len : d.length = 2 * 3 ^ (5 - 1) := by
    dsimp [d]
    rw [subVecInt_len_23c p stationaryMod243 (by omega), hp_len]
  have hzero : sumInt d = 0 := by
    dsimp [d]
    rw [sumInt_subVecInt_23c p stationaryMod243 (by omega), hp_sum, stat243_sum_check]
    omega
  have hdecay := universal_mod3pow_exponential_tv_decay 5 t (by decide) d hd_len hzero
  change C < 2 * R ∧
      2 ^ t * l1NormInt (iterMatVecMul 162 t (syracMatrixMod3Pow 5) d) ≤ C ^ t * l1NormInt d at hdecay
  have hW_len : ∀ r ∈ syracMatrixMod3Pow 5, r.length = 162 := by
    intro r hr
    unfold syracMatrixMod3Pow at hr
    rw [List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    unfold rowMod3Pow
    rw [List.length_map]
    decide
  have hlin := subVecInt_addVec_linearity_23c 162 t (syracMatrixMod3Pow 5) p stationaryMod243 hp_len hpi_len hW_len
  rw [iterMatVecMul_stat243 t] at hlin
  refine ⟨hdecay.1, ?_⟩
  rw [← hlin]
  exact hdecay.2

end CollatzLean